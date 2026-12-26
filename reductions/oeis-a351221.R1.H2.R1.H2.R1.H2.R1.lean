import OMAReductions.R_oeis_a351221_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351221.R1.H2.R1.H2.R1 at n = 750 (cases in [601, 750]). -/

namespace OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1

private theorem exists_601 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 601 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 23, by norm_num, by norm_num⟩
private theorem exists_602 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 602 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 19, 48, 4865, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 603 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 24, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 604 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 24, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 605 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 15, 188, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 606 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 17, 131, 1374, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 607 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 23, 656, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 608 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 23, 656, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 609 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 22, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 610 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 22, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 611 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 41, 613, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 612 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 10, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 613 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 10, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 614 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 14, 37, 1419, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 615 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 29, 639, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 616 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 20, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 617 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 20, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 618 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 73, 248, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 619 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 79, 4567, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 620 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 23, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 621 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 0, 65, 422, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 622 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 65, 422, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 623 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 10, 199, 924, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 624 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 31, 652, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 625 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 25, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 626 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 25, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 627 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 25, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 628 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨21, 42, 2435, 184213, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 629 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 15, 208, 7322, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 630 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 21, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 631 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 5, 585, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 632 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 17, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 633 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 25, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 634 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 25, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 635 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 247, 2651, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 636 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 22, 670, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 637 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 20, 582, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 638 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 3, 202, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 639 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 13, 5, 2271, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 640 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 24, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 641 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 24, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 642 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨11, 7, 193, 33616, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 643 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 1, 515, 5654, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 644 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 47, 498, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 645 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 5, 456, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 646 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 77, 120, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 647 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 23, 171, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 648 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 24, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 649 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 70, 355, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 650 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 7, 180, 2051, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 651 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 8, 59, 84, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 652 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 25, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 653 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 3, 25, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 654 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 23, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 655 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 23, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 656 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 12, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 657 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 21, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 658 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 21, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 659 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 111, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 660 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 3, 71, 350, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 661 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 26, 743, 35421, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 662 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 7, 205, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 663 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 16, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 664 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 22, 688, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 665 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 0, 31, 113, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 666 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 2, 31, 113, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 667 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 18, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 668 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 18, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 669 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 28, 590, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 670 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 2, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 671 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 23, 656, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 672 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 7, 1235, 11082, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 673 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 22, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 674 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 14, 699, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 675 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 18, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 676 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 26, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 677 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 26, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 678 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 26, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 679 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨19, 53, 2021, 39053, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 680 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 20, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 681 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 13, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 682 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 13, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 683 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 19, 337, 16663, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 684 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 26, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 685 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 2, 26, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 686 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 10, 111, 665, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 687 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 215, 3819, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 688 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 1, 35, 34, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 689 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 25, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 690 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 25, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 691 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨19, 48, 1491, 130244, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 692 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 10, 247, 4027, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 693 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 19, 617, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 694 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 1, 3, 1686, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 695 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 4, 35, 678, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 696 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 7, 17, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 697 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 25, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 698 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨15, 29, 182, 85731, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 699 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 11, 43, 1006, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 700 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 22, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 701 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 24, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 702 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 5, 24, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 703 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 3, 26, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 704 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 19, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 705 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 19, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 706 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 5, 630, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 707 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨8, 14, 447, 9407, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 708 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 8, 14, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 709 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 8, 14, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 710 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 7, 65, 354, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 711 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 23, 171, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 712 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 14, 295, 131, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 713 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨5, 1, 120, 3068, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 714 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 1, 41, 672, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 715 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨9, 16, 199, 18850, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 716 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 3, 25, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 717 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 2, 65, 498, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 718 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 5, 23, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 719 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 3, 7, 212, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 720 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 8, 12, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 721 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 6, 21, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 722 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 31, 111, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 723 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 6, 71, 350, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 724 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 4, 247, 4325, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 725 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 40, 670, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 726 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨2, 4, 7, 205, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 727 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 5, 107, 1318, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 728 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 6, 143, 105, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 729 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 0, 27, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 730 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 1, 27, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 731 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 1, 27, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 732 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨3, 5, 79, 158, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 733 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 2, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 734 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 2, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 735 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨12, 14, 1295, 3927, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 736 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨6, 7, 271, 3784, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 737 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 2, 27, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 738 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 9, 3, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 739 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 9, 3, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 740 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 4, 26, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 741 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 4, 26, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 742 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 18, 117, 7189, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 743 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 7, 20, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 744 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 7, 20, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 745 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 6, 23, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 746 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 1, 6, 23, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 747 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨7, 20, 103, 4774, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 748 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 2, 2, 26, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 749 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨4, 2, 31, 1743, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * 750 = x ^ 6 + y ^ 3 + z ^ 2 :=
  ⟨1, 0, 5, 25, by norm_num, by norm_num⟩

private theorem block_601_625 (n : ℕ) (hlo : 601 ≤ n) (hhi : n ≤ 625) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
  · exact exists_601
  · exact exists_602
  · exact exists_603
  · exact exists_604
  · exact exists_605
  · exact exists_606
  · exact exists_607
  · exact exists_608
  · exact exists_609
  · exact exists_610
  · exact exists_611
  · exact exists_612
  · exact exists_613
  · exact exists_614
  · exact exists_615
  · exact exists_616
  · exact exists_617
  · exact exists_618
  · exact exists_619
  · exact exists_620
  · exact exists_621
  · exact exists_622
  · exact exists_623
  · exact exists_624
  · exact exists_625
private theorem block_626_650 (n : ℕ) (hlo : 626 ≤ n) (hhi : n ≤ 650) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
  · exact exists_646
  · exact exists_647
  · exact exists_648
  · exact exists_649
  · exact exists_650
private theorem block_651_675 (n : ℕ) (hlo : 651 ≤ n) (hhi : n ≤ 675) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
  · exact exists_671
  · exact exists_672
  · exact exists_673
  · exact exists_674
  · exact exists_675
private theorem block_676_700 (n : ℕ) (hlo : 676 ≤ n) (hhi : n ≤ 700) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
  · exact exists_696
  · exact exists_697
  · exact exists_698
  · exact exists_699
  · exact exists_700
private theorem block_701_725 (n : ℕ) (hlo : 701 ≤ n) (hhi : n ≤ 725) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
  · exact exists_721
  · exact exists_722
  · exact exists_723
  · exact exists_724
  · exact exists_725
private theorem block_726_750 (n : ℕ) (hlo : 726 ≤ n) (hhi : n ≤ 750) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  interval_cases n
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
  · exact exists_746
  · exact exists_747
  · exact exists_748
  · exact exists_749
  · exact exists_750

private theorem of_range (n : ℕ) (hlo : 601 ≤ n) (hN : n ≤ 750) :
    ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2 := by
  rcases Nat.lt_or_ge n 626 with h626 | h626
  · exact block_601_625 n hlo (Nat.lt_succ_iff.mp h626)
  rcases Nat.lt_or_ge n 651 with h651 | h651
  · exact block_626_650 n h626 (Nat.lt_succ_iff.mp h651)
  rcases Nat.lt_or_ge n 676 with h676 | h676
  · exact block_651_675 n h651 (Nat.lt_succ_iff.mp h676)
  rcases Nat.lt_or_ge n 701 with h701 | h701
  · exact block_676_700 n h676 (Nat.lt_succ_iff.mp h701)
  rcases Nat.lt_or_ge n 726 with h726 | h726
  · exact block_701_725 n h701 (Nat.lt_succ_iff.mp h726)
  exact block_726_750 n h726 hN

def H1 : Prop := ∀ n : ℕ, 600 < n → n ≤ 750 → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

def H2 : Prop := ∀ n : ℕ, 750 < n → ∃ m x y z : ℕ, 0 < m ∧ m ^ 6 * n = x ^ 6 + y ^ 3 + z ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 601 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351221_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 750
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351221_R1_H2_R1_H2_R1_H2_R1

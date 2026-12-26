import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1 at k = 751 (cases in [602, 751]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_602 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 602 :=
  ⟨3, 598, by norm_num, by norm_num, by norm_num⟩
private theorem exists_603 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 603 :=
  ⟨6, 596, by norm_num, by norm_num, by norm_num⟩
private theorem exists_604 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 604 :=
  ⟨1, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_605 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 605 :=
  ⟨1, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_606 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 606 :=
  ⟨2, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_607 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 607 :=
  ⟨3, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_608 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 608 :=
  ⟨5, 602, by norm_num, by norm_num, by norm_num⟩
private theorem exists_609 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 609 :=
  ⟨5, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_610 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 610 :=
  ⟨6, 603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_611 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 611 :=
  ⟨1, 609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_612 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 612 :=
  ⟨2, 609, by norm_num, by norm_num, by norm_num⟩
private theorem exists_613 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 613 :=
  ⟨1, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_614 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 614 :=
  ⟨1, 612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_615 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 615 :=
  ⟨2, 612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_616 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 616 :=
  ⟨3, 612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_617 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 617 :=
  ⟨5, 611, by norm_num, by norm_num, by norm_num⟩
private theorem exists_618 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 618 :=
  ⟨1, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_619 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 619 :=
  ⟨2, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_620 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 620 :=
  ⟨3, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_621 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 621 :=
  ⟨1, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_622 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 622 :=
  ⟨2, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 623 :=
  ⟨3, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 624 :=
  ⟨7, 616, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 625 :=
  ⟨5, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 626 :=
  ⟨6, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 627 :=
  ⟨7, 619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 628 :=
  ⟨1, 626, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 629 :=
  ⟨1, 627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 630 :=
  ⟨2, 627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 631 :=
  ⟨1, 629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 632 :=
  ⟨2, 629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 633 :=
  ⟨3, 629, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 634 :=
  ⟨1, 632, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 635 :=
  ⟨1, 633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 636 :=
  ⟨2, 633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 637 :=
  ⟨3, 633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 638 :=
  ⟨1, 636, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 639 :=
  ⟨2, 636, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 640 :=
  ⟨1, 638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 641 :=
  ⟨2, 638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 642 :=
  ⟨3, 638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 643 :=
  ⟨1, 641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 644 :=
  ⟨2, 641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 645 :=
  ⟨1, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 646 :=
  ⟨2, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 647 :=
  ⟨3, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 648 :=
  ⟨1, 646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 649 :=
  ⟨2, 646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 650 :=
  ⟨3, 646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 651 :=
  ⟨7, 643, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 652 :=
  ⟨5, 646, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 653 :=
  ⟨1, 651, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 654 :=
  ⟨1, 652, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 655 :=
  ⟨1, 653, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 656 :=
  ⟨1, 654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 657 :=
  ⟨2, 654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 658 :=
  ⟨3, 654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 659 :=
  ⟨1, 657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 660 :=
  ⟨2, 657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 661 :=
  ⟨3, 657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 662 :=
  ⟨7, 654, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 663 :=
  ⟨5, 657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 664 :=
  ⟨6, 657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 665 :=
  ⟨7, 657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 666 :=
  ⟨1, 664, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 667 :=
  ⟨2, 664, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 668 :=
  ⟨1, 666, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 669 :=
  ⟨1, 667, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 670 :=
  ⟨1, 668, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 671 :=
  ⟨1, 669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 672 :=
  ⟨2, 669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 673 :=
  ⟨3, 669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 674 :=
  ⟨5, 668, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 675 :=
  ⟨5, 669, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 676 :=
  ⟨1, 674, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 677 :=
  ⟨2, 674, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 678 :=
  ⟨3, 674, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 679 :=
  ⟨10, 668, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 680 :=
  ⟨1, 678, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 681 :=
  ⟨1, 679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 682 :=
  ⟨2, 679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 683 :=
  ⟨1, 681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 684 :=
  ⟨2, 681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 685 :=
  ⟨3, 681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 686 :=
  ⟨6, 679, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 687 :=
  ⟨5, 681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 688 :=
  ⟨6, 681, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 689 :=
  ⟨1, 687, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 690 :=
  ⟨1, 688, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 691 :=
  ⟨1, 689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 692 :=
  ⟨2, 689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 693 :=
  ⟨3, 689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 694 :=
  ⟨1, 692, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 695 :=
  ⟨2, 692, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 696 :=
  ⟨3, 692, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 697 :=
  ⟨7, 689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 698 :=
  ⟨5, 692, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 699 :=
  ⟨6, 692, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 700 :=
  ⟨7, 692, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 701 :=
  ⟨11, 689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 702 :=
  ⟨12, 689, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 703 :=
  ⟨1, 701, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 704 :=
  ⟨1, 702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 705 :=
  ⟨2, 702, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 706 :=
  ⟨1, 704, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 707 :=
  ⟨2, 704, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 708 :=
  ⟨1, 706, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 709 :=
  ⟨2, 706, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 710 :=
  ⟨1, 708, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 711 :=
  ⟨1, 709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 712 :=
  ⟨2, 709, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 713 :=
  ⟨1, 711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 714 :=
  ⟨2, 711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 715 :=
  ⟨1, 713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 716 :=
  ⟨1, 714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 717 :=
  ⟨2, 714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 718 :=
  ⟨3, 714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 719 :=
  ⟨5, 713, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 720 :=
  ⟨5, 714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 721 :=
  ⟨6, 714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 722 :=
  ⟨7, 714, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 723 :=
  ⟨11, 711, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 724 :=
  ⟨1, 722, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 725 :=
  ⟨2, 722, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 726 :=
  ⟨1, 724, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 727 :=
  ⟨2, 724, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 728 :=
  ⟨3, 724, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 729 :=
  ⟨6, 722, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 730 :=
  ⟨1, 728, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 731 :=
  ⟨2, 728, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 732 :=
  ⟨3, 728, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 733 :=
  ⟨1, 731, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 734 :=
  ⟨1, 732, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 735 :=
  ⟨2, 732, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 736 :=
  ⟨1, 734, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 737 :=
  ⟨2, 734, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 738 :=
  ⟨1, 736, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 739 :=
  ⟨2, 736, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 740 :=
  ⟨3, 736, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 741 :=
  ⟨6, 734, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 742 :=
  ⟨5, 736, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 743 :=
  ⟨1, 741, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 744 :=
  ⟨1, 742, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 745 :=
  ⟨1, 743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 746 :=
  ⟨2, 743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 747 :=
  ⟨3, 743, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 748 :=
  ⟨1, 746, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 749 :=
  ⟨2, 746, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 750 :=
  ⟨1, 748, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 751 :=
  ⟨2, 748, by norm_num, by norm_num, by norm_num⟩

private theorem block_602_626 (k : ℕ) (hlo : 602 ≤ k) (hhi : k ≤ 626) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_626
private theorem block_627_651 (k : ℕ) (hlo : 627 ≤ k) (hhi : k ≤ 651) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_651
private theorem block_652_676 (k : ℕ) (hlo : 652 ≤ k) (hhi : k ≤ 676) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_676
private theorem block_677_701 (k : ℕ) (hlo : 677 ≤ k) (hhi : k ≤ 701) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_701
private theorem block_702_726 (k : ℕ) (hlo : 702 ≤ k) (hhi : k ≤ 726) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_726
private theorem block_727_751 (k : ℕ) (hlo : 727 ≤ k) (hhi : k ≤ 751) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_751

private theorem of_range (k : ℕ) (hlo : 602 ≤ k) (hN : k ≤ 751) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 627 with h627 | h627
  · exact block_602_626 k hlo (Nat.lt_succ_iff.mp h627)
  rcases Nat.lt_or_ge k 652 with h652 | h652
  · exact block_627_651 k h627 (Nat.lt_succ_iff.mp h652)
  rcases Nat.lt_or_ge k 677 with h677 | h677
  · exact block_652_676 k h652 (Nat.lt_succ_iff.mp h677)
  rcases Nat.lt_or_ge k 702 with h702 | h702
  · exact block_677_701 k h677 (Nat.lt_succ_iff.mp h702)
  rcases Nat.lt_or_ge k 727 with h727 | h727
  · exact block_702_726 k h702 (Nat.lt_succ_iff.mp h727)
  exact block_727_751 k h727 hN

def H1 : Prop := ∀ k : ℕ, 601 < k → k ≤ 751 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 751 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 602 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 751
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 771 (cases in [622, 771]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_622 (hup : 622 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 622 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 616, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_623 (hup : 623 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 623 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_624 (hup : 624 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 624 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_625 (hup : 625 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 625 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 624, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_626 (hup : 626 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 626 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 623, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_627 (hup : 627 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 627 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 622, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_628 (hup : 628 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 628 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 624, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_629 (hup : 629 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 629 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 623, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_630 (hup : 630 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 630 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 629, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_631 (hup : 631 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 631 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 628, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_632 (hup : 632 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 632 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 630, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_633 (hup : 633 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 633 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 (hup : 634 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 634 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 628, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_635 (hup : 635 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 635 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 632, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_636 (hup : 636 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 636 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_637 (hup : 637 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 637 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 631, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_638 (hup : 638 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 638 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 623, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_639 (hup : 639 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 639 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 638, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_640 (hup : 640 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 640 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 639, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_641 (hup : 641 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 641 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 639, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 (hup : 642 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 642 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_643 (hup : 643 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 643 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 639, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_644 (hup : 644 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 644 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 641, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_645 (hup : 645 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 645 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 644, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_646 (hup : 646 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 646 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 645, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_647 (hup : 647 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 647 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 642, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_648 (hup : 648 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 648 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 644, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_649 (hup : 649 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 649 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_650 (hup : 650 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 650 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_651 (hup : 651 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 651 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 650, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_652 (hup : 652 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 652 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_653 (hup : 653 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 653 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 648, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hup : 654 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 654 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 653, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_655 (hup : 655 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 655 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 651, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_656 (hup : 656 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 656 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 654, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_657 (hup : 657 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 657 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 (hup : 658 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 658 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_659 (hup : 659 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 659 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 650, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hup : 660 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 660 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_661 (hup : 661 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 661 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_662 (hup : 662 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 662 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_663 (hup : 663 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 663 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_664 (hup : 664 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 664 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_665 (hup : 665 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 665 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 (hup : 666 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 666 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 664, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_667 (hup : 667 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 667 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 661, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_668 (hup : 668 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 668 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 659, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_669 (hup : 669 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 669 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 655, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_670 (hup : 670 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 670 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_671 (hup : 671 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 671 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_672 (hup : 672 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 672 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 666, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_673 (hup : 673 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 673 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 670, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_674 (hup : 674 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 674 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 672, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_675 (hup : 675 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 675 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 673, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_676 (hup : 676 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 676 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_677 (hup : 677 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 677 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 671, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_678 (hup : 678 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 678 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 675, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_679 (hup : 679 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 679 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 676, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_680 (hup : 680 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 680 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 678, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hup : 681 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 681 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 680, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 (hup : 682 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 682 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 672, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_683 (hup : 683 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 683 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 678, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hup : 684 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 684 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_685 (hup : 685 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 685 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 682, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_686 (hup : 686 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 686 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 683, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hup : 687 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 687 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 686, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_688 (hup : 688 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 688 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 685, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_689 (hup : 689 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 689 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 687, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 (hup : 690 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 690 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 688, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_691 (hup : 691 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 691 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 690, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_692 (hup : 692 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 692 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 687, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_693 (hup : 693 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 693 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 680, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_694 (hup : 694 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 694 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 690, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_695 (hup : 695 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 695 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 692, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_696 (hup : 696 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 696 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 694, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_697 (hup : 697 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 697 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 691, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_698 (hup : 698 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 698 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨18, 680, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_699 (hup : 699 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 699 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_700 (hup : 700 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 700 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_701 (hup : 701 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 701 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hup : 702 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 702 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 700, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_703 (hup : 703 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 703 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 700, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_704 (hup : 704 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 704 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (hup : 705 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 705 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 704, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 (hup : 706 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 706 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 703, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_707 (hup : 707 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 707 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 696, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_708 (hup : 708 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 708 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 705, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_709 (hup : 709 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 709 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 705, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hup : 710 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 710 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 708, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_711 (hup : 711 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 711 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_712 (hup : 712 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 712 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 711, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_713 (hup : 713 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 713 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 710, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hup : 714 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 714 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 713, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (hup : 715 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 715 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_716 (hup : 716 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 716 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hup : 717 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 717 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_718 (hup : 718 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 718 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_719 (hup : 719 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 719 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 716, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hup : 720 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 720 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_721 (hup : 721 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 721 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 717, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (hup : 722 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 722 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 711, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (hup : 723 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 723 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (hup : 724 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 724 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (hup : 725 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 725 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 719, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hup : 726 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 726 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 725, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (hup : 727 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 727 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 726, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hup : 728 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 728 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 714, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (hup : 729 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 729 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 727, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (hup : 730 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 730 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 729, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (hup : 731 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 731 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 729, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (hup : 732 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 732 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 726, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (hup : 733 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 733 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 724, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hup : 734 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 734 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 728, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (hup : 735 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 735 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 731, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (hup : 736 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 736 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 735, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (hup : 737 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 737 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 732, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (hup : 738 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 738 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (hup : 739 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 739 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 735, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hup : 740 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 740 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 738, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hup : 741 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 741 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 740, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (hup : 742 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 742 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (hup : 743 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 743 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 740, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hup : 744 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 744 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (hup : 745 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 745 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 744, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (hup : 746 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 746 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hup : 747 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 747 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 746, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (hup : 748 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 748 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 744, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (hup : 749 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 749 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨17, 732, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hup : 750 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 750 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 749, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (hup : 751 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 751 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 745, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hup : 752 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 752 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 750, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (hup : 753 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 753 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 748, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (hup : 754 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 754 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (hup : 755 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 755 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 752, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hup : 756 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 756 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 755, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (hup : 757 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 757 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 751, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hup : 758 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 758 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (hup : 759 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 759 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 754, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (hup : 760 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 760 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 754, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (hup : 761 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 761 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hup : 762 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 762 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (hup : 763 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 763 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 760, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (hup : 764 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 764 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 762, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (hup : 765 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 765 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 761, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (hup : 766 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 766 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (hup : 767 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 767 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (hup : 768 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 768 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (hup : 769 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 769 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 766, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hup : 770 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 770 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 767, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (hup : 771 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 771 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 765, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_622_646 (n : ℕ) (hlo : 622 ≤ n) (hhi : n ≤ 646) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_622 h0
  · exact exists_623 h0
  · exact exists_624 h0
  · exact exists_625 h0
  · exact exists_626 h0
  · exact exists_627 h0
  · exact exists_628 h0
  · exact exists_629 h0
  · exact exists_630 h0
  · exact exists_631 h0
  · exact exists_632 h0
  · exact exists_633 h0
  · exact exists_634 h0
  · exact exists_635 h0
  · exact exists_636 h0
  · exact exists_637 h0
  · exact exists_638 h0
  · exact exists_639 h0
  · exact exists_640 h0
  · exact exists_641 h0
  · exact exists_642 h0
  · exact exists_643 h0
  · exact exists_644 h0
  · exact exists_645 h0
  · exact exists_646 h0
private theorem block_647_671 (n : ℕ) (hlo : 647 ≤ n) (hhi : n ≤ 671) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_647 h0
  · exact exists_648 h0
  · exact exists_649 h0
  · exact exists_650 h0
  · exact exists_651 h0
  · exact exists_652 h0
  · exact exists_653 h0
  · exact exists_654 h0
  · exact exists_655 h0
  · exact exists_656 h0
  · exact exists_657 h0
  · exact exists_658 h0
  · exact exists_659 h0
  · exact exists_660 h0
  · exact exists_661 h0
  · exact exists_662 h0
  · exact exists_663 h0
  · exact exists_664 h0
  · exact exists_665 h0
  · exact exists_666 h0
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
private theorem block_672_696 (n : ℕ) (hlo : 672 ≤ n) (hhi : n ≤ 696) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_672 h0
  · exact exists_673 h0
  · exact exists_674 h0
  · exact exists_675 h0
  · exact exists_676 h0
  · exact exists_677 h0
  · exact exists_678 h0
  · exact exists_679 h0
  · exact exists_680 h0
  · exact exists_681 h0
  · exact exists_682 h0
  · exact exists_683 h0
  · exact exists_684 h0
  · exact exists_685 h0
  · exact exists_686 h0
  · exact exists_687 h0
  · exact exists_688 h0
  · exact exists_689 h0
  · exact exists_690 h0
  · exact exists_691 h0
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
private theorem block_697_721 (n : ℕ) (hlo : 697 ≤ n) (hhi : n ≤ 721) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_697 h0
  · exact exists_698 h0
  · exact exists_699 h0
  · exact exists_700 h0
  · exact exists_701 h0
  · exact exists_702 h0
  · exact exists_703 h0
  · exact exists_704 h0
  · exact exists_705 h0
  · exact exists_706 h0
  · exact exists_707 h0
  · exact exists_708 h0
  · exact exists_709 h0
  · exact exists_710 h0
  · exact exists_711 h0
  · exact exists_712 h0
  · exact exists_713 h0
  · exact exists_714 h0
  · exact exists_715 h0
  · exact exists_716 h0
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
private theorem block_722_746 (n : ℕ) (hlo : 722 ≤ n) (hhi : n ≤ 746) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
  · exact exists_726 h0
  · exact exists_727 h0
  · exact exists_728 h0
  · exact exists_729 h0
  · exact exists_730 h0
  · exact exists_731 h0
  · exact exists_732 h0
  · exact exists_733 h0
  · exact exists_734 h0
  · exact exists_735 h0
  · exact exists_736 h0
  · exact exists_737 h0
  · exact exists_738 h0
  · exact exists_739 h0
  · exact exists_740 h0
  · exact exists_741 h0
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
private theorem block_747_771 (n : ℕ) (hlo : 747 ≤ n) (hhi : n ≤ 771) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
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

private theorem of_range (n : ℕ) (hlo : 622 ≤ n) (hN : n ≤ 771) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 647 with h647 | h647
  · exact block_622_646 n hlo (Nat.lt_succ_iff.mp h647) h0
  rcases Nat.lt_or_ge n 672 with h672 | h672
  · exact block_647_671 n h647 (Nat.lt_succ_iff.mp h672) h0
  rcases Nat.lt_or_ge n 697 with h697 | h697
  · exact block_672_696 n h672 (Nat.lt_succ_iff.mp h697) h0
  rcases Nat.lt_or_ge n 722 with h722 | h722
  · exact block_697_721 n h697 (Nat.lt_succ_iff.mp h722) h0
  rcases Nat.lt_or_ge n 747 with h747 | h747
  · exact block_722_746 n h722 (Nat.lt_succ_iff.mp h747) h0
  exact block_747_771 n h747 hN h0

def H1 : Prop := ∀ n : ℕ, 621 < n → n ≤ 771 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 771 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 622 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 771
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

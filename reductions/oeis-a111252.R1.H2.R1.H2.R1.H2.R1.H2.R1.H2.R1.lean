import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 800 (cases in [651, 800]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_651 (hm : 651 % 3 = 2) (hp : (2 * 651 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 651 ^ 2 < p ∧ p < (651 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_652 (hm : 652 % 3 = 2) (hp : (2 * 652 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 652 ^ 2 < p ∧ p < (652 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_653 (hm : 653 % 3 = 2) (hp : (2 * 653 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 653 ^ 2 < p ∧ p < (653 + 1) ^ 2 :=
  ⟨426421, by norm_num, by norm_num, by norm_num⟩
private theorem exists_654 (hm : 654 % 3 = 2) (hp : (2 * 654 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 654 ^ 2 < p ∧ p < (654 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_655 (hm : 655 % 3 = 2) (hp : (2 * 655 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 655 ^ 2 < p ∧ p < (655 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_656 (hm : 656 % 3 = 2) (hp : (2 * 656 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 656 ^ 2 < p ∧ p < (656 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_657 (hm : 657 % 3 = 2) (hp : (2 * 657 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 657 ^ 2 < p ∧ p < (657 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_658 (hm : 658 % 3 = 2) (hp : (2 * 658 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 658 ^ 2 < p ∧ p < (658 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_659 (hm : 659 % 3 = 2) (hp : (2 * 659 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 659 ^ 2 < p ∧ p < (659 + 1) ^ 2 :=
  ⟨434293, by norm_num, by norm_num, by norm_num⟩
private theorem exists_660 (hm : 660 % 3 = 2) (hp : (2 * 660 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 660 ^ 2 < p ∧ p < (660 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_661 (hm : 661 % 3 = 2) (hp : (2 * 661 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 661 ^ 2 < p ∧ p < (661 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_662 (hm : 662 % 3 = 2) (hp : (2 * 662 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 662 ^ 2 < p ∧ p < (662 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_663 (hm : 663 % 3 = 2) (hp : (2 * 663 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 663 ^ 2 < p ∧ p < (663 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_664 (hm : 664 % 3 = 2) (hp : (2 * 664 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 664 ^ 2 < p ∧ p < (664 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_665 (hm : 665 % 3 = 2) (hp : (2 * 665 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 665 ^ 2 < p ∧ p < (665 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_666 (hm : 666 % 3 = 2) (hp : (2 * 666 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 666 ^ 2 < p ∧ p < (666 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_667 (hm : 667 % 3 = 2) (hp : (2 * 667 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 667 ^ 2 < p ∧ p < (667 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_668 (hm : 668 % 3 = 2) (hp : (2 * 668 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 668 ^ 2 < p ∧ p < (668 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_669 (hm : 669 % 3 = 2) (hp : (2 * 669 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 669 ^ 2 < p ∧ p < (669 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_670 (hm : 670 % 3 = 2) (hp : (2 * 670 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 670 ^ 2 < p ∧ p < (670 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_671 (hm : 671 % 3 = 2) (hp : (2 * 671 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 671 ^ 2 < p ∧ p < (671 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_672 (hm : 672 % 3 = 2) (hp : (2 * 672 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 672 ^ 2 < p ∧ p < (672 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_673 (hm : 673 % 3 = 2) (hp : (2 * 673 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 673 ^ 2 < p ∧ p < (673 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_674 (hm : 674 % 3 = 2) (hp : (2 * 674 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 674 ^ 2 < p ∧ p < (674 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_675 (hm : 675 % 3 = 2) (hp : (2 * 675 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 675 ^ 2 < p ∧ p < (675 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_676 (hm : 676 % 3 = 2) (hp : (2 * 676 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 676 ^ 2 < p ∧ p < (676 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_677 (hm : 677 % 3 = 2) (hp : (2 * 677 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 677 ^ 2 < p ∧ p < (677 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_678 (hm : 678 % 3 = 2) (hp : (2 * 678 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 678 ^ 2 < p ∧ p < (678 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_679 (hm : 679 % 3 = 2) (hp : (2 * 679 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 679 ^ 2 < p ∧ p < (679 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_680 (hm : 680 % 3 = 2) (hp : (2 * 680 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 680 ^ 2 < p ∧ p < (680 + 1) ^ 2 :=
  ⟨462401, by norm_num, by norm_num, by norm_num⟩
private theorem exists_681 (hm : 681 % 3 = 2) (hp : (2 * 681 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 681 ^ 2 < p ∧ p < (681 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_682 (hm : 682 % 3 = 2) (hp : (2 * 682 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 682 ^ 2 < p ∧ p < (682 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_683 (hm : 683 % 3 = 2) (hp : (2 * 683 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 683 ^ 2 < p ∧ p < (683 + 1) ^ 2 :=
  ⟨466517, by norm_num, by norm_num, by norm_num⟩
private theorem exists_684 (hm : 684 % 3 = 2) (hp : (2 * 684 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 684 ^ 2 < p ∧ p < (684 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_685 (hm : 685 % 3 = 2) (hp : (2 * 685 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 685 ^ 2 < p ∧ p < (685 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_686 (hm : 686 % 3 = 2) (hp : (2 * 686 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 686 ^ 2 < p ∧ p < (686 + 1) ^ 2 :=
  ⟨470597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_687 (hm : 687 % 3 = 2) (hp : (2 * 687 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 687 ^ 2 < p ∧ p < (687 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_688 (hm : 688 % 3 = 2) (hp : (2 * 688 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 688 ^ 2 < p ∧ p < (688 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_689 (hm : 689 % 3 = 2) (hp : (2 * 689 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 689 ^ 2 < p ∧ p < (689 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_690 (hm : 690 % 3 = 2) (hp : (2 * 690 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 690 ^ 2 < p ∧ p < (690 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_691 (hm : 691 % 3 = 2) (hp : (2 * 691 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 691 ^ 2 < p ∧ p < (691 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_692 (hm : 692 % 3 = 2) (hp : (2 * 692 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 692 ^ 2 < p ∧ p < (692 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_693 (hm : 693 % 3 = 2) (hp : (2 * 693 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 693 ^ 2 < p ∧ p < (693 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_694 (hm : 694 % 3 = 2) (hp : (2 * 694 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 694 ^ 2 < p ∧ p < (694 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_695 (hm : 695 % 3 = 2) (hp : (2 * 695 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 695 ^ 2 < p ∧ p < (695 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_696 (hm : 696 % 3 = 2) (hp : (2 * 696 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 696 ^ 2 < p ∧ p < (696 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_697 (hm : 697 % 3 = 2) (hp : (2 * 697 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 697 ^ 2 < p ∧ p < (697 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_698 (hm : 698 % 3 = 2) (hp : (2 * 698 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 698 ^ 2 < p ∧ p < (698 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_699 (hm : 699 % 3 = 2) (hp : (2 * 699 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 699 ^ 2 < p ∧ p < (699 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_700 (hm : 700 % 3 = 2) (hp : (2 * 700 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 700 ^ 2 < p ∧ p < (700 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_701 (hm : 701 % 3 = 2) (hp : (2 * 701 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 701 ^ 2 < p ∧ p < (701 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_702 (hm : 702 % 3 = 2) (hp : (2 * 702 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 702 ^ 2 < p ∧ p < (702 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_703 (hm : 703 % 3 = 2) (hp : (2 * 703 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 703 ^ 2 < p ∧ p < (703 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_704 (hm : 704 % 3 = 2) (hp : (2 * 704 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 704 ^ 2 < p ∧ p < (704 + 1) ^ 2 :=
  ⟨495617, by norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (hm : 705 % 3 = 2) (hp : (2 * 705 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 705 ^ 2 < p ∧ p < (705 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_706 (hm : 706 % 3 = 2) (hp : (2 * 706 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 706 ^ 2 < p ∧ p < (706 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_707 (hm : 707 % 3 = 2) (hp : (2 * 707 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 707 ^ 2 < p ∧ p < (707 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_708 (hm : 708 % 3 = 2) (hp : (2 * 708 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 708 ^ 2 < p ∧ p < (708 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_709 (hm : 709 % 3 = 2) (hp : (2 * 709 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 709 ^ 2 < p ∧ p < (709 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_710 (hm : 710 % 3 = 2) (hp : (2 * 710 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 710 ^ 2 < p ∧ p < (710 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_711 (hm : 711 % 3 = 2) (hp : (2 * 711 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 711 ^ 2 < p ∧ p < (711 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_712 (hm : 712 % 3 = 2) (hp : (2 * 712 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 712 ^ 2 < p ∧ p < (712 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_713 (hm : 713 % 3 = 2) (hp : (2 * 713 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 713 ^ 2 < p ∧ p < (713 + 1) ^ 2 :=
  ⟨508373, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 (hm : 714 % 3 = 2) (hp : (2 * 714 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 714 ^ 2 < p ∧ p < (714 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_715 (hm : 715 % 3 = 2) (hp : (2 * 715 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 715 ^ 2 < p ∧ p < (715 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_716 (hm : 716 % 3 = 2) (hp : (2 * 716 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 716 ^ 2 < p ∧ p < (716 + 1) ^ 2 :=
  ⟨512657, by norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (hm : 717 % 3 = 2) (hp : (2 * 717 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 717 ^ 2 < p ∧ p < (717 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_718 (hm : 718 % 3 = 2) (hp : (2 * 718 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 718 ^ 2 < p ∧ p < (718 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_719 (hm : 719 % 3 = 2) (hp : (2 * 719 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 719 ^ 2 < p ∧ p < (719 + 1) ^ 2 :=
  ⟨516973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hm : 720 % 3 = 2) (hp : (2 * 720 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 720 ^ 2 < p ∧ p < (720 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_721 (hm : 721 % 3 = 2) (hp : (2 * 721 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 721 ^ 2 < p ∧ p < (721 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_722 (hm : 722 % 3 = 2) (hp : (2 * 722 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 722 ^ 2 < p ∧ p < (722 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_723 (hm : 723 % 3 = 2) (hp : (2 * 723 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 723 ^ 2 < p ∧ p < (723 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_724 (hm : 724 % 3 = 2) (hp : (2 * 724 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 724 ^ 2 < p ∧ p < (724 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_725 (hm : 725 % 3 = 2) (hp : (2 * 725 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 725 ^ 2 < p ∧ p < (725 + 1) ^ 2 :=
  ⟨525641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (hm : 726 % 3 = 2) (hp : (2 * 726 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 726 ^ 2 < p ∧ p < (726 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_727 (hm : 727 % 3 = 2) (hp : (2 * 727 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 727 ^ 2 < p ∧ p < (727 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_728 (hm : 728 % 3 = 2) (hp : (2 * 728 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 728 ^ 2 < p ∧ p < (728 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_729 (hm : 729 % 3 = 2) (hp : (2 * 729 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 729 ^ 2 < p ∧ p < (729 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_730 (hm : 730 % 3 = 2) (hp : (2 * 730 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 730 ^ 2 < p ∧ p < (730 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_731 (hm : 731 % 3 = 2) (hp : (2 * 731 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 731 ^ 2 < p ∧ p < (731 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_732 (hm : 732 % 3 = 2) (hp : (2 * 732 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 732 ^ 2 < p ∧ p < (732 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_733 (hm : 733 % 3 = 2) (hp : (2 * 733 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 733 ^ 2 < p ∧ p < (733 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_734 (hm : 734 % 3 = 2) (hp : (2 * 734 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 734 ^ 2 < p ∧ p < (734 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_735 (hm : 735 % 3 = 2) (hp : (2 * 735 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 735 ^ 2 < p ∧ p < (735 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_736 (hm : 736 % 3 = 2) (hp : (2 * 736 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 736 ^ 2 < p ∧ p < (736 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_737 (hm : 737 % 3 = 2) (hp : (2 * 737 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 737 ^ 2 < p ∧ p < (737 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_738 (hm : 738 % 3 = 2) (hp : (2 * 738 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 738 ^ 2 < p ∧ p < (738 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_739 (hm : 739 % 3 = 2) (hp : (2 * 739 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 739 ^ 2 < p ∧ p < (739 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_740 (hm : 740 % 3 = 2) (hp : (2 * 740 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 740 ^ 2 < p ∧ p < (740 + 1) ^ 2 :=
  ⟨547601, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (hm : 741 % 3 = 2) (hp : (2 * 741 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 741 ^ 2 < p ∧ p < (741 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_742 (hm : 742 % 3 = 2) (hp : (2 * 742 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 742 ^ 2 < p ∧ p < (742 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_743 (hm : 743 % 3 = 2) (hp : (2 * 743 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 743 ^ 2 < p ∧ p < (743 + 1) ^ 2 :=
  ⟨552053, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hm : 744 % 3 = 2) (hp : (2 * 744 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 744 ^ 2 < p ∧ p < (744 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_745 (hm : 745 % 3 = 2) (hp : (2 * 745 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 745 ^ 2 < p ∧ p < (745 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_746 (hm : 746 % 3 = 2) (hp : (2 * 746 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 746 ^ 2 < p ∧ p < (746 + 1) ^ 2 :=
  ⟨556519, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (hm : 747 % 3 = 2) (hp : (2 * 747 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 747 ^ 2 < p ∧ p < (747 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_748 (hm : 748 % 3 = 2) (hp : (2 * 748 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 748 ^ 2 < p ∧ p < (748 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_749 (hm : 749 % 3 = 2) (hp : (2 * 749 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 749 ^ 2 < p ∧ p < (749 + 1) ^ 2 :=
  ⟨561019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (hm : 750 % 3 = 2) (hp : (2 * 750 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 750 ^ 2 < p ∧ p < (750 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_751 (hm : 751 % 3 = 2) (hp : (2 * 751 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 751 ^ 2 < p ∧ p < (751 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_752 (hm : 752 % 3 = 2) (hp : (2 * 752 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 752 ^ 2 < p ∧ p < (752 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_753 (hm : 753 % 3 = 2) (hp : (2 * 753 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 753 ^ 2 < p ∧ p < (753 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_754 (hm : 754 % 3 = 2) (hp : (2 * 754 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 754 ^ 2 < p ∧ p < (754 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_755 (hm : 755 % 3 = 2) (hp : (2 * 755 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 755 ^ 2 < p ∧ p < (755 + 1) ^ 2 :=
  ⟨570029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (hm : 756 % 3 = 2) (hp : (2 * 756 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 756 ^ 2 < p ∧ p < (756 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_757 (hm : 757 % 3 = 2) (hp : (2 * 757 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 757 ^ 2 < p ∧ p < (757 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_758 (hm : 758 % 3 = 2) (hp : (2 * 758 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 758 ^ 2 < p ∧ p < (758 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_759 (hm : 759 % 3 = 2) (hp : (2 * 759 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 759 ^ 2 < p ∧ p < (759 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_760 (hm : 760 % 3 = 2) (hp : (2 * 760 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 760 ^ 2 < p ∧ p < (760 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_761 (hm : 761 % 3 = 2) (hp : (2 * 761 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 761 ^ 2 < p ∧ p < (761 + 1) ^ 2 :=
  ⟨579133, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hm : 762 % 3 = 2) (hp : (2 * 762 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 762 ^ 2 < p ∧ p < (762 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_763 (hm : 763 % 3 = 2) (hp : (2 * 763 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 763 ^ 2 < p ∧ p < (763 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_764 (hm : 764 % 3 = 2) (hp : (2 * 764 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 764 ^ 2 < p ∧ p < (764 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_765 (hm : 765 % 3 = 2) (hp : (2 * 765 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 765 ^ 2 < p ∧ p < (765 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_766 (hm : 766 % 3 = 2) (hp : (2 * 766 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 766 ^ 2 < p ∧ p < (766 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_767 (hm : 767 % 3 = 2) (hp : (2 * 767 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 767 ^ 2 < p ∧ p < (767 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_768 (hm : 768 % 3 = 2) (hp : (2 * 768 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 768 ^ 2 < p ∧ p < (768 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_769 (hm : 769 % 3 = 2) (hp : (2 * 769 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 769 ^ 2 < p ∧ p < (769 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_770 (hm : 770 % 3 = 2) (hp : (2 * 770 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 770 ^ 2 < p ∧ p < (770 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_771 (hm : 771 % 3 = 2) (hp : (2 * 771 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 771 ^ 2 < p ∧ p < (771 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_772 (hm : 772 % 3 = 2) (hp : (2 * 772 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 772 ^ 2 < p ∧ p < (772 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_773 (hm : 773 % 3 = 2) (hp : (2 * 773 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 773 ^ 2 < p ∧ p < (773 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_774 (hm : 774 % 3 = 2) (hp : (2 * 774 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 774 ^ 2 < p ∧ p < (774 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_775 (hm : 775 % 3 = 2) (hp : (2 * 775 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 775 ^ 2 < p ∧ p < (775 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_776 (hm : 776 % 3 = 2) (hp : (2 * 776 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 776 ^ 2 < p ∧ p < (776 + 1) ^ 2 :=
  ⟨602179, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (hm : 777 % 3 = 2) (hp : (2 * 777 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 777 ^ 2 < p ∧ p < (777 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_778 (hm : 778 % 3 = 2) (hp : (2 * 778 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 778 ^ 2 < p ∧ p < (778 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_779 (hm : 779 % 3 = 2) (hp : (2 * 779 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 779 ^ 2 < p ∧ p < (779 + 1) ^ 2 :=
  ⟨606847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (hm : 780 % 3 = 2) (hp : (2 * 780 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 780 ^ 2 < p ∧ p < (780 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_781 (hm : 781 % 3 = 2) (hp : (2 * 781 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 781 ^ 2 < p ∧ p < (781 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_782 (hm : 782 % 3 = 2) (hp : (2 * 782 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 782 ^ 2 < p ∧ p < (782 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_783 (hm : 783 % 3 = 2) (hp : (2 * 783 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 783 ^ 2 < p ∧ p < (783 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_784 (hm : 784 % 3 = 2) (hp : (2 * 784 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 784 ^ 2 < p ∧ p < (784 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_785 (hm : 785 % 3 = 2) (hp : (2 * 785 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 785 ^ 2 < p ∧ p < (785 + 1) ^ 2 :=
  ⟨616229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (hm : 786 % 3 = 2) (hp : (2 * 786 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 786 ^ 2 < p ∧ p < (786 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_787 (hm : 787 % 3 = 2) (hp : (2 * 787 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 787 ^ 2 < p ∧ p < (787 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_788 (hm : 788 % 3 = 2) (hp : (2 * 788 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 788 ^ 2 < p ∧ p < (788 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_789 (hm : 789 % 3 = 2) (hp : (2 * 789 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 789 ^ 2 < p ∧ p < (789 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_790 (hm : 790 % 3 = 2) (hp : (2 * 790 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 790 ^ 2 < p ∧ p < (790 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_791 (hm : 791 % 3 = 2) (hp : (2 * 791 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 791 ^ 2 < p ∧ p < (791 + 1) ^ 2 :=
  ⟨625697, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (hm : 792 % 3 = 2) (hp : (2 * 792 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 792 ^ 2 < p ∧ p < (792 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_793 (hm : 793 % 3 = 2) (hp : (2 * 793 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 793 ^ 2 < p ∧ p < (793 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_794 (hm : 794 % 3 = 2) (hp : (2 * 794 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 794 ^ 2 < p ∧ p < (794 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_795 (hm : 795 % 3 = 2) (hp : (2 * 795 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 795 ^ 2 < p ∧ p < (795 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_796 (hm : 796 % 3 = 2) (hp : (2 * 796 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 796 ^ 2 < p ∧ p < (796 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_797 (hm : 797 % 3 = 2) (hp : (2 * 797 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 797 ^ 2 < p ∧ p < (797 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_798 (hm : 798 % 3 = 2) (hp : (2 * 798 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 798 ^ 2 < p ∧ p < (798 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_799 (hm : 799 % 3 = 2) (hp : (2 * 799 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 799 ^ 2 < p ∧ p < (799 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_800 (hm : 800 % 3 = 2) (hp : (2 * 800 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 800 ^ 2 < p ∧ p < (800 + 1) ^ 2 :=
  ⟨640007, by norm_num, by norm_num, by norm_num⟩

private theorem block_651_675 (k : ℕ) (hlo : 651 ≤ k) (hhi : k ≤ 675) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_651 h0 h1
  · exact exists_652 h0 h1
  · exact exists_653 h0 h1
  · exact exists_654 h0 h1
  · exact exists_655 h0 h1
  · exact exists_656 h0 h1
  · exact exists_657 h0 h1
  · exact exists_658 h0 h1
  · exact exists_659 h0 h1
  · exact exists_660 h0 h1
  · exact exists_661 h0 h1
  · exact exists_662 h0 h1
  · exact exists_663 h0 h1
  · exact exists_664 h0 h1
  · exact exists_665 h0 h1
  · exact exists_666 h0 h1
  · exact exists_667 h0 h1
  · exact exists_668 h0 h1
  · exact exists_669 h0 h1
  · exact exists_670 h0 h1
  · exact exists_671 h0 h1
  · exact exists_672 h0 h1
  · exact exists_673 h0 h1
  · exact exists_674 h0 h1
  · exact exists_675 h0 h1
private theorem block_676_700 (k : ℕ) (hlo : 676 ≤ k) (hhi : k ≤ 700) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_676 h0 h1
  · exact exists_677 h0 h1
  · exact exists_678 h0 h1
  · exact exists_679 h0 h1
  · exact exists_680 h0 h1
  · exact exists_681 h0 h1
  · exact exists_682 h0 h1
  · exact exists_683 h0 h1
  · exact exists_684 h0 h1
  · exact exists_685 h0 h1
  · exact exists_686 h0 h1
  · exact exists_687 h0 h1
  · exact exists_688 h0 h1
  · exact exists_689 h0 h1
  · exact exists_690 h0 h1
  · exact exists_691 h0 h1
  · exact exists_692 h0 h1
  · exact exists_693 h0 h1
  · exact exists_694 h0 h1
  · exact exists_695 h0 h1
  · exact exists_696 h0 h1
  · exact exists_697 h0 h1
  · exact exists_698 h0 h1
  · exact exists_699 h0 h1
  · exact exists_700 h0 h1
private theorem block_701_725 (k : ℕ) (hlo : 701 ≤ k) (hhi : k ≤ 725) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_701 h0 h1
  · exact exists_702 h0 h1
  · exact exists_703 h0 h1
  · exact exists_704 h0 h1
  · exact exists_705 h0 h1
  · exact exists_706 h0 h1
  · exact exists_707 h0 h1
  · exact exists_708 h0 h1
  · exact exists_709 h0 h1
  · exact exists_710 h0 h1
  · exact exists_711 h0 h1
  · exact exists_712 h0 h1
  · exact exists_713 h0 h1
  · exact exists_714 h0 h1
  · exact exists_715 h0 h1
  · exact exists_716 h0 h1
  · exact exists_717 h0 h1
  · exact exists_718 h0 h1
  · exact exists_719 h0 h1
  · exact exists_720 h0 h1
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
private theorem block_726_750 (k : ℕ) (hlo : 726 ≤ k) (hhi : k ≤ 750) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_726 h0 h1
  · exact exists_727 h0 h1
  · exact exists_728 h0 h1
  · exact exists_729 h0 h1
  · exact exists_730 h0 h1
  · exact exists_731 h0 h1
  · exact exists_732 h0 h1
  · exact exists_733 h0 h1
  · exact exists_734 h0 h1
  · exact exists_735 h0 h1
  · exact exists_736 h0 h1
  · exact exists_737 h0 h1
  · exact exists_738 h0 h1
  · exact exists_739 h0 h1
  · exact exists_740 h0 h1
  · exact exists_741 h0 h1
  · exact exists_742 h0 h1
  · exact exists_743 h0 h1
  · exact exists_744 h0 h1
  · exact exists_745 h0 h1
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
private theorem block_751_775 (k : ℕ) (hlo : 751 ≤ k) (hhi : k ≤ 775) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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
private theorem block_776_800 (k : ℕ) (hlo : 776 ≤ k) (hhi : k ≤ 800) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 651 ≤ k) (hN : k ≤ 800) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 676 with h676 | h676
  · exact block_651_675 k hlo (Nat.lt_succ_iff.mp h676) h0 h1
  rcases Nat.lt_or_ge k 701 with h701 | h701
  · exact block_676_700 k h676 (Nat.lt_succ_iff.mp h701) h0 h1
  rcases Nat.lt_or_ge k 726 with h726 | h726
  · exact block_701_725 k h701 (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge k 751 with h751 | h751
  · exact block_726_750 k h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge k 776 with h776 | h776
  · exact block_751_775 k h751 (Nat.lt_succ_iff.mp h776) h0 h1
  exact block_776_800 k h776 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 650 < k → k ≤ 800 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 800 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 651 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 800
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a132399_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H1.R1.H2.R1 at n = 816 (cases in [667, 816]). -/

namespace OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a132399

private theorem exists_667 (he : Even 667) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 667 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_668 (he : Even 668) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 668 :=
  ⟨653, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_669 (he : Even 669) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 669 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_670 (he : Even 670) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 670 :=
  ⟨499, 18, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_671 (he : Even 671) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 671 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_672 (he : Even 672) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 672 :=
  ⟨617, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_673 (he : Even 673) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 673 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_674 (he : Even 674) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 674 :=
  ⟨673, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_675 (he : Even 675) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 675 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_676 (he : Even 676) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 676 :=
  ⟨673, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_677 (he : Even 677) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 677 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_678 (he : Even 678) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 678 :=
  ⟨677, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_679 (he : Even 679) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 679 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_680 (he : Even 680) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 680 :=
  ⟨677, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_681 (he : Even 681) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 681 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_682 (he : Even 682) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 682 :=
  ⟨661, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_683 (he : Even 683) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 683 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_684 (he : Even 684) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 684 :=
  ⟨683, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_685 (he : Even 685) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 685 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_686 (he : Even 686) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 686 :=
  ⟨683, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_687 (he : Even 687) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 687 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_688 (he : Even 688) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 688 :=
  ⟨673, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_689 (he : Even 689) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 689 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_690 (he : Even 690) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 690 :=
  ⟨599, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_691 (he : Even 691) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 691 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_692 (he : Even 692) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 692 :=
  ⟨691, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_693 (he : Even 693) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 693 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_694 (he : Even 694) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 694 :=
  ⟨691, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_695 (he : Even 695) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 695 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_696 (he : Even 696) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 696 :=
  ⟨641, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_697 (he : Even 697) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 697 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_698 (he : Even 698) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 698 :=
  ⟨683, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_699 (he : Even 699) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 699 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_700 (he : Even 700) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 700 :=
  ⟨547, 17, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_701 (he : Even 701) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 701 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_702 (he : Even 702) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 702 :=
  ⟨701, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_703 (he : Even 703) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 703 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_704 (he : Even 704) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 704 :=
  ⟨701, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_705 (he : Even 705) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 705 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_706 (he : Even 706) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 706 :=
  ⟨691, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_707 (he : Even 707) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 707 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_708 (he : Even 708) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 708 :=
  ⟨653, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_709 (he : Even 709) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 709 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_710 (he : Even 710) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 710 :=
  ⟨709, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_711 (he : Even 711) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 711 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_712 (he : Even 712) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 712 :=
  ⟨709, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_713 (he : Even 713) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 713 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_714 (he : Even 714) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 714 :=
  ⟨659, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_715 (he : Even 715) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 715 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_716 (he : Even 716) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 716 :=
  ⟨701, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_717 (he : Even 717) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 717 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_718 (he : Even 718) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 718 :=
  ⟨673, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_719 (he : Even 719) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 719 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_720 (he : Even 720) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 720 :=
  ⟨719, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_721 (he : Even 721) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 721 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_722 (he : Even 722) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 722 :=
  ⟨719, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_723 (he : Even 723) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 723 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_724 (he : Even 724) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 724 :=
  ⟨709, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_725 (he : Even 725) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 725 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_726 (he : Even 726) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 726 :=
  ⟨401, 25, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_727 (he : Even 727) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 727 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_728 (he : Even 728) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 728 :=
  ⟨727, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_729 (he : Even 729) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 729 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_730 (he : Even 730) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 730 :=
  ⟨727, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_731 (he : Even 731) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 731 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_732 (he : Even 732) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 732 :=
  ⟨677, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_733 (he : Even 733) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 733 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_734 (he : Even 734) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 734 :=
  ⟨733, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_735 (he : Even 735) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 735 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_736 (he : Even 736) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 736 :=
  ⟨733, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_737 (he : Even 737) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 737 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_738 (he : Even 738) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 738 :=
  ⟨683, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_739 (he : Even 739) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 739 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_740 (he : Even 740) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 740 :=
  ⟨739, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_741 (he : Even 741) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 741 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_742 (he : Even 742) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 742 :=
  ⟨739, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_743 (he : Even 743) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 743 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_744 (he : Even 744) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 744 :=
  ⟨743, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_745 (he : Even 745) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 745 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_746 (he : Even 746) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 746 :=
  ⟨743, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_747 (he : Even 747) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 747 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_748 (he : Even 748) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 748 :=
  ⟨733, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_749 (he : Even 749) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 749 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_750 (he : Even 750) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 750 :=
  ⟨659, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_751 (he : Even 751) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 751 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_752 (he : Even 752) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 752 :=
  ⟨751, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_753 (he : Even 753) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 753 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_754 (he : Even 754) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 754 :=
  ⟨751, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_755 (he : Even 755) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 755 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_756 (he : Even 756) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 756 :=
  ⟨701, 10, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_757 (he : Even 757) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 757 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_758 (he : Even 758) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 758 :=
  ⟨757, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_759 (he : Even 759) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 759 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_760 (he : Even 760) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 760 :=
  ⟨757, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_761 (he : Even 761) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 761 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_762 (he : Even 762) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 762 :=
  ⟨761, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_763 (he : Even 763) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 763 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_764 (he : Even 764) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 764 :=
  ⟨761, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_765 (he : Even 765) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 765 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_766 (he : Even 766) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 766 :=
  ⟨751, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_767 (he : Even 767) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 767 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_768 (he : Even 768) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 768 :=
  ⟨677, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_769 (he : Even 769) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 769 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_770 (he : Even 770) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 770 :=
  ⟨769, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_771 (he : Even 771) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 771 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_772 (he : Even 772) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 772 :=
  ⟨769, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_773 (he : Even 773) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 773 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_774 (he : Even 774) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 774 :=
  ⟨773, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_775 (he : Even 775) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 775 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_776 (he : Even 776) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 776 :=
  ⟨773, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_777 (he : Even 777) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 777 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_778 (he : Even 778) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 778 :=
  ⟨757, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_779 (he : Even 779) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 779 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_780 (he : Even 780) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 780 :=
  ⟨0, 39, Or.inl rfl, by norm_num [T]⟩
private theorem exists_781 (he : Even 781) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 781 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_782 (he : Even 782) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 782 :=
  ⟨761, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_783 (he : Even 783) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 783 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_784 (he : Even 784) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 784 :=
  ⟨769, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_785 (he : Even 785) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 785 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_786 (he : Even 786) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 786 :=
  ⟨461, 25, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_787 (he : Even 787) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 787 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_788 (he : Even 788) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 788 :=
  ⟨787, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_789 (he : Even 789) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 789 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_790 (he : Even 790) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 790 :=
  ⟨787, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_791 (he : Even 791) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 791 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_792 (he : Even 792) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 792 :=
  ⟨701, 13, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_793 (he : Even 793) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 793 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_794 (he : Even 794) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 794 :=
  ⟨773, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_795 (he : Even 795) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 795 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_796 (he : Even 796) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 796 :=
  ⟨751, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_797 (he : Even 797) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 797 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_798 (he : Even 798) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 798 :=
  ⟨797, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_799 (he : Even 799) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 799 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_800 (he : Even 800) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 800 :=
  ⟨797, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_801 (he : Even 801) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 801 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_802 (he : Even 802) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 802 :=
  ⟨787, 5, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_803 (he : Even 803) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 803 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_804 (he : Even 804) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 804 :=
  ⟨479, 25, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_805 (he : Even 805) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 805 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_806 (he : Even 806) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 806 :=
  ⟨761, 9, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_807 (he : Even 807) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 807 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_808 (he : Even 808) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 808 :=
  ⟨787, 6, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_809 (he : Even 809) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 809 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_810 (he : Even 810) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 810 :=
  ⟨809, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_811 (he : Even 811) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 811 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_812 (he : Even 812) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 812 :=
  ⟨811, 1, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_813 (he : Even 813) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 813 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_814 (he : Even 814) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 814 :=
  ⟨811, 2, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_815 (he : Even 815) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 815 :=
  by rcases he with ⟨j, hj⟩; omega
private theorem exists_816 (he : Even 816) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 816 :=
  ⟨761, 10, Or.inr (by norm_num), by norm_num [T]⟩

private theorem block_667_691 (n : ℕ) (hlo : 667 ≤ n) (hhi : n ≤ 691) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_667 h0
  · exact exists_668 h0
  · exact exists_669 h0
  · exact exists_670 h0
  · exact exists_671 h0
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
private theorem block_692_716 (n : ℕ) (hlo : 692 ≤ n) (hhi : n ≤ 716) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_692 h0
  · exact exists_693 h0
  · exact exists_694 h0
  · exact exists_695 h0
  · exact exists_696 h0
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
private theorem block_717_741 (n : ℕ) (hlo : 717 ≤ n) (hhi : n ≤ 741) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_717 h0
  · exact exists_718 h0
  · exact exists_719 h0
  · exact exists_720 h0
  · exact exists_721 h0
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
private theorem block_742_766 (n : ℕ) (hlo : 742 ≤ n) (hhi : n ≤ 766) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_742 h0
  · exact exists_743 h0
  · exact exists_744 h0
  · exact exists_745 h0
  · exact exists_746 h0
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
private theorem block_767_791 (n : ℕ) (hlo : 767 ≤ n) (hhi : n ≤ 791) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_767 h0
  · exact exists_768 h0
  · exact exists_769 h0
  · exact exists_770 h0
  · exact exists_771 h0
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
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
private theorem block_792_816 (n : ℕ) (hlo : 792 ≤ n) (hhi : n ≤ 816) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  interval_cases n
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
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

private theorem of_range (n : ℕ) (hlo : 667 ≤ n) (hN : n ≤ 816) (h0 : Even n) :
    ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n := by
  rcases Nat.lt_or_ge n 692 with h692 | h692
  · exact block_667_691 n hlo (Nat.lt_succ_iff.mp h692) h0
  rcases Nat.lt_or_ge n 717 with h717 | h717
  · exact block_692_716 n h692 (Nat.lt_succ_iff.mp h717) h0
  rcases Nat.lt_or_ge n 742 with h742 | h742
  · exact block_717_741 n h717 (Nat.lt_succ_iff.mp h742) h0
  rcases Nat.lt_or_ge n 767 with h767 | h767
  · exact block_742_766 n h742 (Nat.lt_succ_iff.mp h767) h0
  rcases Nat.lt_or_ge n 792 with h792 | h792
  · exact block_767_791 n h767 (Nat.lt_succ_iff.mp h792) h0
  exact block_792_816 n h792 hN h0

def H1 : Prop := ∀ n : ℕ, 666 < n → n ≤ 816 → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 816 < n → Even n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 667 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 816
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H1_R1_H2_R1_H2_R1

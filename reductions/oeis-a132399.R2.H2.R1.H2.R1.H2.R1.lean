import OMAReductions.R_oeis_a132399_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a132399.R2.H2.R1.H2.R1 at n = 816 (cases in [667, 816]). -/

namespace OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a132399

private theorem exists_667 (ho : Odd 667) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 667 :=
  ⟨661, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_668 (ho : Odd 668) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 668 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_669 (ho : Odd 669) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 669 :=
  ⟨659, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_670 (ho : Odd 670) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 670 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_671 (ho : Odd 671) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 671 :=
  ⟨661, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_672 (ho : Odd 672) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 672 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_673 (ho : Odd 673) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 673 :=
  ⟨673, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_674 (ho : Odd 674) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 674 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_675 (ho : Odd 675) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 675 :=
  ⟨647, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_676 (ho : Odd 676) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 676 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_677 (ho : Odd 677) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 677 :=
  ⟨677, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_678 (ho : Odd 678) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 678 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_679 (ho : Odd 679) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 679 :=
  ⟨673, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_680 (ho : Odd 680) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 680 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_681 (ho : Odd 681) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 681 :=
  ⟨653, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_682 (ho : Odd 682) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 682 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_683 (ho : Odd 683) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 683 :=
  ⟨683, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_684 (ho : Odd 684) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 684 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_685 (ho : Odd 685) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 685 :=
  ⟨619, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_686 (ho : Odd 686) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 686 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_687 (ho : Odd 687) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 687 :=
  ⟨677, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_688 (ho : Odd 688) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 688 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_689 (ho : Odd 689) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 689 :=
  ⟨683, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_690 (ho : Odd 690) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 690 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_691 (ho : Odd 691) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 691 :=
  ⟨691, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_692 (ho : Odd 692) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 692 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_693 (ho : Odd 693) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 693 :=
  ⟨683, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_694 (ho : Odd 694) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 694 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_695 (ho : Odd 695) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 695 :=
  ⟨659, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_696 (ho : Odd 696) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 696 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_697 (ho : Odd 697) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 697 :=
  ⟨691, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_698 (ho : Odd 698) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 698 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_699 (ho : Odd 699) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 699 :=
  ⟨563, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_700 (ho : Odd 700) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 700 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_701 (ho : Odd 701) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 701 :=
  ⟨701, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_702 (ho : Odd 702) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 702 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_703 (ho : Odd 703) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 703 :=
  ⟨73, 35, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_704 (ho : Odd 704) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 704 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_705 (ho : Odd 705) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 705 :=
  ⟨677, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_706 (ho : Odd 706) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 706 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_707 (ho : Odd 707) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 707 :=
  ⟨701, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_708 (ho : Odd 708) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 708 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_709 (ho : Odd 709) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 709 :=
  ⟨709, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_710 (ho : Odd 710) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 710 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_711 (ho : Odd 711) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 711 :=
  ⟨701, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_712 (ho : Odd 712) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 712 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_713 (ho : Odd 713) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 713 :=
  ⟨677, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_714 (ho : Odd 714) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 714 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_715 (ho : Odd 715) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 715 :=
  ⟨709, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_716 (ho : Odd 716) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 716 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_717 (ho : Odd 717) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 717 :=
  ⟨311, 28, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_718 (ho : Odd 718) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 718 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_719 (ho : Odd 719) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 719 :=
  ⟨719, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_720 (ho : Odd 720) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 720 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_721 (ho : Odd 721) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 721 :=
  ⟨643, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_722 (ho : Odd 722) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 722 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_723 (ho : Odd 723) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 723 :=
  ⟨587, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_724 (ho : Odd 724) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 724 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_725 (ho : Odd 725) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 725 :=
  ⟨719, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_726 (ho : Odd 726) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 726 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_727 (ho : Odd 727) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 727 :=
  ⟨727, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_728 (ho : Odd 728) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 728 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_729 (ho : Odd 729) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 729 :=
  ⟨719, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_730 (ho : Odd 730) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 730 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_731 (ho : Odd 731) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 731 :=
  ⟨653, 12, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_732 (ho : Odd 732) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 732 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_733 (ho : Odd 733) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 733 :=
  ⟨733, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_734 (ho : Odd 734) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 734 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_735 (ho : Odd 735) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 735 :=
  ⟨599, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_736 (ho : Odd 736) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 736 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_737 (ho : Odd 737) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 737 :=
  ⟨727, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_738 (ho : Odd 738) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 738 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_739 (ho : Odd 739) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 739 :=
  ⟨739, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_740 (ho : Odd 740) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 740 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_741 (ho : Odd 741) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 741 :=
  ⟨0, 38, Or.inl rfl, by norm_num [T]⟩
private theorem exists_742 (ho : Odd 742) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 742 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_743 (ho : Odd 743) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 743 :=
  ⟨743, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_744 (ho : Odd 744) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 744 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_745 (ho : Odd 745) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 745 :=
  ⟨739, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_746 (ho : Odd 746) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 746 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_747 (ho : Odd 747) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 747 :=
  ⟨719, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_748 (ho : Odd 748) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 748 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_749 (ho : Odd 749) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 749 :=
  ⟨743, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_750 (ho : Odd 750) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 750 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_751 (ho : Odd 751) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 751 :=
  ⟨751, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_752 (ho : Odd 752) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 752 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_753 (ho : Odd 753) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 753 :=
  ⟨743, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_754 (ho : Odd 754) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 754 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_755 (ho : Odd 755) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 755 :=
  ⟨727, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_756 (ho : Odd 756) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 756 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_757 (ho : Odd 757) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 757 :=
  ⟨757, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_758 (ho : Odd 758) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 758 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_759 (ho : Odd 759) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 759 :=
  ⟨569, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_760 (ho : Odd 760) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 760 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_761 (ho : Odd 761) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 761 :=
  ⟨761, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_762 (ho : Odd 762) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 762 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_763 (ho : Odd 763) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 763 :=
  ⟨757, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_764 (ho : Odd 764) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 764 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_765 (ho : Odd 765) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 765 :=
  ⟨359, 28, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_766 (ho : Odd 766) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 766 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_767 (ho : Odd 767) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 767 :=
  ⟨761, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_768 (ho : Odd 768) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 768 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_769 (ho : Odd 769) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 769 :=
  ⟨769, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_770 (ho : Odd 770) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 770 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_771 (ho : Odd 771) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 771 :=
  ⟨761, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_772 (ho : Odd 772) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 772 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_773 (ho : Odd 773) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 773 :=
  ⟨773, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_774 (ho : Odd 774) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 774 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_775 (ho : Odd 775) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 775 :=
  ⟨769, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_776 (ho : Odd 776) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 776 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_777 (ho : Odd 777) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 777 :=
  ⟨641, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_778 (ho : Odd 778) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 778 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_779 (ho : Odd 779) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 779 :=
  ⟨773, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_780 (ho : Odd 780) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 780 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_781 (ho : Odd 781) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 781 :=
  ⟨661, 15, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_782 (ho : Odd 782) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 782 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_783 (ho : Odd 783) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 783 :=
  ⟨773, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_784 (ho : Odd 784) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 784 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_785 (ho : Odd 785) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 785 :=
  ⟨757, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_786 (ho : Odd 786) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 786 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_787 (ho : Odd 787) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 787 :=
  ⟨787, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_788 (ho : Odd 788) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 788 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_789 (ho : Odd 789) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 789 :=
  ⟨761, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_790 (ho : Odd 790) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 790 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_791 (ho : Odd 791) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 791 :=
  ⟨601, 19, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_792 (ho : Odd 792) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 792 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_793 (ho : Odd 793) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 793 :=
  ⟨787, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_794 (ho : Odd 794) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 794 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_795 (ho : Odd 795) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 795 :=
  ⟨659, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_796 (ho : Odd 796) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 796 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_797 (ho : Odd 797) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 797 :=
  ⟨797, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_798 (ho : Odd 798) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 798 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_799 (ho : Odd 799) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 799 :=
  ⟨733, 11, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_800 (ho : Odd 800) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 800 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_801 (ho : Odd 801) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 801 :=
  ⟨773, 7, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_802 (ho : Odd 802) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 802 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_803 (ho : Odd 803) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 803 :=
  ⟨797, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_804 (ho : Odd 804) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 804 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_805 (ho : Odd 805) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 805 :=
  ⟨769, 8, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_806 (ho : Odd 806) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 806 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_807 (ho : Odd 807) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 807 :=
  ⟨797, 4, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_808 (ho : Odd 808) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 808 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_809 (ho : Odd 809) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 809 :=
  ⟨809, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_810 (ho : Odd 810) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 810 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_811 (ho : Odd 811) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 811 :=
  ⟨811, 0, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_812 (ho : Odd 812) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 812 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_813 (ho : Odd 813) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 813 :=
  ⟨677, 16, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_814 (ho : Odd 814) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 814 :=
  by rcases ho with ⟨j, hj⟩; omega
private theorem exists_815 (ho : Odd 815) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 815 :=
  ⟨809, 3, Or.inr (by norm_num), by norm_num [T]⟩
private theorem exists_816 (ho : Odd 816) : ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = 816 :=
  by rcases ho with ⟨j, hj⟩; omega

private theorem block_667_691 (n : ℕ) (hlo : 667 ≤ n) (hhi : n ≤ 691) (h0 : Odd n) :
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
private theorem block_692_716 (n : ℕ) (hlo : 692 ≤ n) (hhi : n ≤ 716) (h0 : Odd n) :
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
private theorem block_717_741 (n : ℕ) (hlo : 717 ≤ n) (hhi : n ≤ 741) (h0 : Odd n) :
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
private theorem block_742_766 (n : ℕ) (hlo : 742 ≤ n) (hhi : n ≤ 766) (h0 : Odd n) :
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
private theorem block_767_791 (n : ℕ) (hlo : 767 ≤ n) (hhi : n ≤ 791) (h0 : Odd n) :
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
private theorem block_792_816 (n : ℕ) (hlo : 792 ≤ n) (hhi : n ≤ 816) (h0 : Odd n) :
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

private theorem of_range (n : ℕ) (hlo : 667 ≤ n) (hN : n ≤ 816) (h0 : Odd n) :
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

def H1 : Prop := ∀ n : ℕ, 666 < n → n ≤ 816 → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

def H2 : Prop := ∀ n : ℕ, 816 < n → Odd n → ∃ p k : ℕ, (p = 0 ∨ p.Prime) ∧ p + T k = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 667 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a132399_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 816
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a132399_R2_H2_R1_H2_R1_H2_R1

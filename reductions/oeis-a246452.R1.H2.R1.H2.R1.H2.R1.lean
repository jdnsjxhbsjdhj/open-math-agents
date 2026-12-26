import OMAReductions.R_oeis_a246452_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a246452.R1.H2.R1.H2.R1 at m = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a246452_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a246452

private theorem exists_701 (ha : InA 701) (hg : 1 < 701) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 701 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_702 (ha : InA 702) (hg : 1 < 702) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 702 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_703 (ha : InA 703) (hg : 1 < 703) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 703 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_704 (ha : InA 704) (hg : 1 < 704) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 704 = a + b :=
  ⟨4, 700, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_705 (ha : InA 705) (hg : 1 < 705) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 705 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_706 (ha : InA 706) (hg : 1 < 706) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 706 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_707 (ha : InA 707) (hg : 1 < 707) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 707 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_708 (ha : InA 708) (hg : 1 < 708) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 708 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_709 (ha : InA 709) (hg : 1 < 709) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 709 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_710 (ha : InA 710) (hg : 1 < 710) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 710 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_711 (ha : InA 711) (hg : 1 < 711) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 711 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_712 (ha : InA 712) (hg : 1 < 712) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 712 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_713 (ha : InA 713) (hg : 1 < 713) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 713 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_714 (ha : InA 714) (hg : 1 < 714) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 714 = a + b :=
  ⟨10, 704, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_715 (ha : InA 715) (hg : 1 < 715) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 715 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_716 (ha : InA 716) (hg : 1 < 716) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 716 = a + b :=
  ⟨2, 714, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_717 (ha : InA 717) (hg : 1 < 717) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 717 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_718 (ha : InA 718) (hg : 1 < 718) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 718 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_719 (ha : InA 719) (hg : 1 < 719) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 719 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_720 (ha : InA 720) (hg : 1 < 720) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 720 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_721 (ha : InA 721) (hg : 1 < 721) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 721 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_722 (ha : InA 722) (hg : 1 < 722) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 722 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_723 (ha : InA 723) (hg : 1 < 723) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 723 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_724 (ha : InA 724) (hg : 1 < 724) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 724 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_725 (ha : InA 725) (hg : 1 < 725) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 725 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_726 (ha : InA 726) (hg : 1 < 726) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 726 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_727 (ha : InA 727) (hg : 1 < 727) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 727 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_728 (ha : InA 728) (hg : 1 < 728) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 728 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_729 (ha : InA 729) (hg : 1 < 729) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 729 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_730 (ha : InA 730) (hg : 1 < 730) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 730 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_731 (ha : InA 731) (hg : 1 < 731) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 731 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_732 (ha : InA 732) (hg : 1 < 732) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 732 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_733 (ha : InA 733) (hg : 1 < 733) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 733 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_734 (ha : InA 734) (hg : 1 < 734) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 734 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_735 (ha : InA 735) (hg : 1 < 735) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 735 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_736 (ha : InA 736) (hg : 1 < 736) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 736 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_737 (ha : InA 737) (hg : 1 < 737) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 737 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_738 (ha : InA 738) (hg : 1 < 738) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 738 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_739 (ha : InA 739) (hg : 1 < 739) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 739 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_740 (ha : InA 740) (hg : 1 < 740) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 740 = a + b :=
  ⟨24, 716, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (ha : InA 741) (hg : 1 < 741) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 741 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_742 (ha : InA 742) (hg : 1 < 742) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 742 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_743 (ha : InA 743) (hg : 1 < 743) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 743 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_744 (ha : InA 744) (hg : 1 < 744) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 744 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_745 (ha : InA 745) (hg : 1 < 745) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 745 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_746 (ha : InA 746) (hg : 1 < 746) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 746 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_747 (ha : InA 747) (hg : 1 < 747) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 747 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_748 (ha : InA 748) (hg : 1 < 748) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 748 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_749 (ha : InA 749) (hg : 1 < 749) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 749 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_750 (ha : InA 750) (hg : 1 < 750) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 750 = a + b :=
  ⟨10, 740, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (ha : InA 751) (hg : 1 < 751) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 751 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_752 (ha : InA 752) (hg : 1 < 752) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 752 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_753 (ha : InA 753) (hg : 1 < 753) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 753 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_754 (ha : InA 754) (hg : 1 < 754) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 754 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_755 (ha : InA 755) (hg : 1 < 755) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 755 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_756 (ha : InA 756) (hg : 1 < 756) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 756 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_757 (ha : InA 757) (hg : 1 < 757) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 757 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_758 (ha : InA 758) (hg : 1 < 758) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 758 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_759 (ha : InA 759) (hg : 1 < 759) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 759 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_760 (ha : InA 760) (hg : 1 < 760) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 760 = a + b :=
  ⟨10, 750, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (ha : InA 761) (hg : 1 < 761) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 761 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_762 (ha : InA 762) (hg : 1 < 762) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 762 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_763 (ha : InA 763) (hg : 1 < 763) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 763 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_764 (ha : InA 764) (hg : 1 < 764) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 764 = a + b :=
  ⟨4, 760, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (ha : InA 765) (hg : 1 < 765) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 765 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_766 (ha : InA 766) (hg : 1 < 766) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 766 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_767 (ha : InA 767) (hg : 1 < 767) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 767 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_768 (ha : InA 768) (hg : 1 < 768) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 768 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_769 (ha : InA 769) (hg : 1 < 769) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 769 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_770 (ha : InA 770) (hg : 1 < 770) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 770 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_771 (ha : InA 771) (hg : 1 < 771) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 771 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_772 (ha : InA 772) (hg : 1 < 772) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 772 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_773 (ha : InA 773) (hg : 1 < 773) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 773 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_774 (ha : InA 774) (hg : 1 < 774) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 774 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_775 (ha : InA 775) (hg : 1 < 775) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 775 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_776 (ha : InA 776) (hg : 1 < 776) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 776 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_777 (ha : InA 777) (hg : 1 < 777) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 777 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_778 (ha : InA 778) (hg : 1 < 778) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 778 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_779 (ha : InA 779) (hg : 1 < 779) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 779 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_780 (ha : InA 780) (hg : 1 < 780) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 780 = a + b :=
  ⟨16, 764, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (ha : InA 781) (hg : 1 < 781) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 781 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_782 (ha : InA 782) (hg : 1 < 782) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 782 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_783 (ha : InA 783) (hg : 1 < 783) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 783 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_784 (ha : InA 784) (hg : 1 < 784) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 784 = a + b :=
  ⟨4, 780, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (ha : InA 785) (hg : 1 < 785) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 785 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_786 (ha : InA 786) (hg : 1 < 786) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 786 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_787 (ha : InA 787) (hg : 1 < 787) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 787 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_788 (ha : InA 788) (hg : 1 < 788) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 788 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_789 (ha : InA 789) (hg : 1 < 789) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 789 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_790 (ha : InA 790) (hg : 1 < 790) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 790 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_791 (ha : InA 791) (hg : 1 < 791) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 791 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_792 (ha : InA 792) (hg : 1 < 792) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 792 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_793 (ha : InA 793) (hg : 1 < 793) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 793 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_794 (ha : InA 794) (hg : 1 < 794) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 794 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_795 (ha : InA 795) (hg : 1 < 795) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 795 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_796 (ha : InA 796) (hg : 1 < 796) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 796 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_797 (ha : InA 797) (hg : 1 < 797) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 797 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_798 (ha : InA 798) (hg : 1 < 798) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 798 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_799 (ha : InA 799) (hg : 1 < 799) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 799 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_800 (ha : InA 800) (hg : 1 < 800) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 800 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_801 (ha : InA 801) (hg : 1 < 801) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 801 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_802 (ha : InA 802) (hg : 1 < 802) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 802 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_803 (ha : InA 803) (hg : 1 < 803) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 803 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_804 (ha : InA 804) (hg : 1 < 804) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 804 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_805 (ha : InA 805) (hg : 1 < 805) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 805 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_806 (ha : InA 806) (hg : 1 < 806) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 806 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_807 (ha : InA 807) (hg : 1 < 807) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 807 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_808 (ha : InA 808) (hg : 1 < 808) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 808 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_809 (ha : InA 809) (hg : 1 < 809) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 809 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_810 (ha : InA 810) (hg : 1 < 810) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 810 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_811 (ha : InA 811) (hg : 1 < 811) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 811 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_812 (ha : InA 812) (hg : 1 < 812) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 812 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_813 (ha : InA 813) (hg : 1 < 813) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 813 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_814 (ha : InA 814) (hg : 1 < 814) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 814 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_815 (ha : InA 815) (hg : 1 < 815) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 815 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_816 (ha : InA 816) (hg : 1 < 816) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 816 = a + b :=
  ⟨36, 780, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (ha : InA 817) (hg : 1 < 817) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 817 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_818 (ha : InA 818) (hg : 1 < 818) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 818 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_819 (ha : InA 819) (hg : 1 < 819) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 819 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_820 (ha : InA 820) (hg : 1 < 820) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 820 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_821 (ha : InA 821) (hg : 1 < 821) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 821 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_822 (ha : InA 822) (hg : 1 < 822) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 822 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_823 (ha : InA 823) (hg : 1 < 823) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 823 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_824 (ha : InA 824) (hg : 1 < 824) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 824 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_825 (ha : InA 825) (hg : 1 < 825) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 825 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_826 (ha : InA 826) (hg : 1 < 826) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 826 = a + b :=
  ⟨10, 816, by unfold InA; norm_num, by unfold InA; norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (ha : InA 827) (hg : 1 < 827) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 827 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_828 (ha : InA 828) (hg : 1 < 828) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 828 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_829 (ha : InA 829) (hg : 1 < 829) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 829 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_830 (ha : InA 830) (hg : 1 < 830) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 830 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_831 (ha : InA 831) (hg : 1 < 831) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 831 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_832 (ha : InA 832) (hg : 1 < 832) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 832 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_833 (ha : InA 833) (hg : 1 < 833) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 833 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_834 (ha : InA 834) (hg : 1 < 834) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 834 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_835 (ha : InA 835) (hg : 1 < 835) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 835 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_836 (ha : InA 836) (hg : 1 < 836) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 836 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_837 (ha : InA 837) (hg : 1 < 837) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 837 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_838 (ha : InA 838) (hg : 1 < 838) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 838 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_839 (ha : InA 839) (hg : 1 < 839) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 839 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_840 (ha : InA 840) (hg : 1 < 840) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 840 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_841 (ha : InA 841) (hg : 1 < 841) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 841 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_842 (ha : InA 842) (hg : 1 < 842) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 842 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_843 (ha : InA 843) (hg : 1 < 843) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 843 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_844 (ha : InA 844) (hg : 1 < 844) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 844 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_845 (ha : InA 845) (hg : 1 < 845) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 845 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_846 (ha : InA 846) (hg : 1 < 846) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 846 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_847 (ha : InA 847) (hg : 1 < 847) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 847 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_848 (ha : InA 848) (hg : 1 < 848) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 848 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_849 (ha : InA 849) (hg : 1 < 849) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 849 = a + b :=
  absurd ha (by unfold InA; norm_num)
private theorem exists_850 (ha : InA 850) (hg : 1 < 850) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ 850 = a + b :=
  absurd ha (by unfold InA; norm_num)

private theorem block_701_725 (m : ℕ) (hlo : 701 ≤ m) (hhi : m ≤ 725) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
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
private theorem block_726_750 (m : ℕ) (hlo : 726 ≤ m) (hhi : m ≤ 750) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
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
private theorem block_751_775 (m : ℕ) (hlo : 751 ≤ m) (hhi : m ≤ 775) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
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
private theorem block_776_800 (m : ℕ) (hlo : 776 ≤ m) (hhi : m ≤ 800) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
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
private theorem block_801_825 (m : ℕ) (hlo : 801 ≤ m) (hhi : m ≤ 825) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_801 h0 h1
  · exact exists_802 h0 h1
  · exact exists_803 h0 h1
  · exact exists_804 h0 h1
  · exact exists_805 h0 h1
  · exact exists_806 h0 h1
  · exact exists_807 h0 h1
  · exact exists_808 h0 h1
  · exact exists_809 h0 h1
  · exact exists_810 h0 h1
  · exact exists_811 h0 h1
  · exact exists_812 h0 h1
  · exact exists_813 h0 h1
  · exact exists_814 h0 h1
  · exact exists_815 h0 h1
  · exact exists_816 h0 h1
  · exact exists_817 h0 h1
  · exact exists_818 h0 h1
  · exact exists_819 h0 h1
  · exact exists_820 h0 h1
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
private theorem block_826_850 (m : ℕ) (hlo : 826 ≤ m) (hhi : m ≤ 850) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  interval_cases m
  · exact exists_826 h0 h1
  · exact exists_827 h0 h1
  · exact exists_828 h0 h1
  · exact exists_829 h0 h1
  · exact exists_830 h0 h1
  · exact exists_831 h0 h1
  · exact exists_832 h0 h1
  · exact exists_833 h0 h1
  · exact exists_834 h0 h1
  · exact exists_835 h0 h1
  · exact exists_836 h0 h1
  · exact exists_837 h0 h1
  · exact exists_838 h0 h1
  · exact exists_839 h0 h1
  · exact exists_840 h0 h1
  · exact exists_841 h0 h1
  · exact exists_842 h0 h1
  · exact exists_843 h0 h1
  · exact exists_844 h0 h1
  · exact exists_845 h0 h1
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1

private theorem of_range (m : ℕ) (hlo : 701 ≤ m) (hN : m ≤ 850) (h0 : InA m) (h1 : 1 < m) :
    ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b := by
  rcases Nat.lt_or_ge m 726 with h726 | h726
  · exact block_701_725 m hlo (Nat.lt_succ_iff.mp h726) h0 h1
  rcases Nat.lt_or_ge m 751 with h751 | h751
  · exact block_726_750 m h726 (Nat.lt_succ_iff.mp h751) h0 h1
  rcases Nat.lt_or_ge m 776 with h776 | h776
  · exact block_751_775 m h751 (Nat.lt_succ_iff.mp h776) h0 h1
  rcases Nat.lt_or_ge m 801 with h801 | h801
  · exact block_776_800 m h776 (Nat.lt_succ_iff.mp h801) h0 h1
  rcases Nat.lt_or_ge m 826 with h826 | h826
  · exact block_801_825 m h801 (Nat.lt_succ_iff.mp h826) h0 h1
  exact block_826_850 m h826 hN h0 h1

def H1 : Prop := ∀ m : ℕ, 700 < m → m ≤ 850 → InA m → 1 < m → ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

def H2 : Prop := ∀ m : ℕ, 850 < m → InA m → 1 < m → ∃ a b : ℕ, InA a ∧ InA b ∧ a ≤ b ∧ m = a + b

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1
  have hl : 701 ≤ m := by omega
  exact of_range m hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a246452_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1
  by_cases hle : m ≤ 850
  · exact h1 m hlo hle a0 a1
  · exact h2 m (by omega) a0 a1

end OMA.R_oeis_a246452_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a196935_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a196935.R1.H1.R1.H2.R1.H2.R1 at p = 850 (cases in [701, 850]). -/

namespace OMA.R_oeis_a196935_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_701 (hp : Nat.Prime 701) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 701 :=
  ⟨3, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_702 (hp : Nat.Prime 702) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 702 :=
  absurd hp (by norm_num)
private theorem exists_703 (hp : Nat.Prime 703) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 703 :=
  absurd hp (by norm_num)
private theorem exists_704 (hp : Nat.Prime 704) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 704 :=
  absurd hp (by norm_num)
private theorem exists_705 (hp : Nat.Prime 705) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 705 :=
  absurd hp (by norm_num)
private theorem exists_706 (hp : Nat.Prime 706) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 706 :=
  absurd hp (by norm_num)
private theorem exists_707 (hp : Nat.Prime 707) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 707 :=
  absurd hp (by norm_num)
private theorem exists_708 (hp : Nat.Prime 708) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 708 :=
  absurd hp (by norm_num)
private theorem exists_709 (hp : Nat.Prime 709) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 709 :=
  ⟨19, 1399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_710 (hp : Nat.Prime 710) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 710 :=
  absurd hp (by norm_num)
private theorem exists_711 (hp : Nat.Prime 711) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 711 :=
  absurd hp (by norm_num)
private theorem exists_712 (hp : Nat.Prime 712) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 712 :=
  absurd hp (by norm_num)
private theorem exists_713 (hp : Nat.Prime 713) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 713 :=
  absurd hp (by norm_num)
private theorem exists_714 (hp : Nat.Prime 714) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 714 :=
  absurd hp (by norm_num)
private theorem exists_715 (hp : Nat.Prime 715) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 715 :=
  absurd hp (by norm_num)
private theorem exists_716 (hp : Nat.Prime 716) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 716 :=
  absurd hp (by norm_num)
private theorem exists_717 (hp : Nat.Prime 717) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 717 :=
  absurd hp (by norm_num)
private theorem exists_718 (hp : Nat.Prime 718) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 718 :=
  absurd hp (by norm_num)
private theorem exists_719 (hp : Nat.Prime 719) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 719 :=
  ⟨5, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_720 (hp : Nat.Prime 720) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 720 :=
  absurd hp (by norm_num)
private theorem exists_721 (hp : Nat.Prime 721) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 721 :=
  absurd hp (by norm_num)
private theorem exists_722 (hp : Nat.Prime 722) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 722 :=
  absurd hp (by norm_num)
private theorem exists_723 (hp : Nat.Prime 723) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 723 :=
  absurd hp (by norm_num)
private theorem exists_724 (hp : Nat.Prime 724) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 724 :=
  absurd hp (by norm_num)
private theorem exists_725 (hp : Nat.Prime 725) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 725 :=
  absurd hp (by norm_num)
private theorem exists_726 (hp : Nat.Prime 726) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 726 :=
  absurd hp (by norm_num)
private theorem exists_727 (hp : Nat.Prime 727) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 727 :=
  ⟨3, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (hp : Nat.Prime 728) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 728 :=
  absurd hp (by norm_num)
private theorem exists_729 (hp : Nat.Prime 729) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 729 :=
  absurd hp (by norm_num)
private theorem exists_730 (hp : Nat.Prime 730) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 730 :=
  absurd hp (by norm_num)
private theorem exists_731 (hp : Nat.Prime 731) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 731 :=
  absurd hp (by norm_num)
private theorem exists_732 (hp : Nat.Prime 732) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 732 :=
  absurd hp (by norm_num)
private theorem exists_733 (hp : Nat.Prime 733) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 733 :=
  ⟨7, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (hp : Nat.Prime 734) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 734 :=
  absurd hp (by norm_num)
private theorem exists_735 (hp : Nat.Prime 735) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 735 :=
  absurd hp (by norm_num)
private theorem exists_736 (hp : Nat.Prime 736) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 736 :=
  absurd hp (by norm_num)
private theorem exists_737 (hp : Nat.Prime 737) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 737 :=
  absurd hp (by norm_num)
private theorem exists_738 (hp : Nat.Prime 738) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 738 :=
  absurd hp (by norm_num)
private theorem exists_739 (hp : Nat.Prime 739) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 739 :=
  ⟨7, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (hp : Nat.Prime 740) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 740 :=
  absurd hp (by norm_num)
private theorem exists_741 (hp : Nat.Prime 741) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 741 :=
  absurd hp (by norm_num)
private theorem exists_742 (hp : Nat.Prime 742) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 742 :=
  absurd hp (by norm_num)
private theorem exists_743 (hp : Nat.Prime 743) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 743 :=
  ⟨3, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (hp : Nat.Prime 744) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 744 :=
  absurd hp (by norm_num)
private theorem exists_745 (hp : Nat.Prime 745) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 745 :=
  absurd hp (by norm_num)
private theorem exists_746 (hp : Nat.Prime 746) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 746 :=
  absurd hp (by norm_num)
private theorem exists_747 (hp : Nat.Prime 747) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 747 :=
  absurd hp (by norm_num)
private theorem exists_748 (hp : Nat.Prime 748) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 748 :=
  absurd hp (by norm_num)
private theorem exists_749 (hp : Nat.Prime 749) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 749 :=
  absurd hp (by norm_num)
private theorem exists_750 (hp : Nat.Prime 750) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 750 :=
  absurd hp (by norm_num)
private theorem exists_751 (hp : Nat.Prime 751) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 751 :=
  ⟨3, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (hp : Nat.Prime 752) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 752 :=
  absurd hp (by norm_num)
private theorem exists_753 (hp : Nat.Prime 753) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 753 :=
  absurd hp (by norm_num)
private theorem exists_754 (hp : Nat.Prime 754) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 754 :=
  absurd hp (by norm_num)
private theorem exists_755 (hp : Nat.Prime 755) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 755 :=
  absurd hp (by norm_num)
private theorem exists_756 (hp : Nat.Prime 756) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 756 :=
  absurd hp (by norm_num)
private theorem exists_757 (hp : Nat.Prime 757) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 757 :=
  ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (hp : Nat.Prime 758) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 758 :=
  absurd hp (by norm_num)
private theorem exists_759 (hp : Nat.Prime 759) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 759 :=
  absurd hp (by norm_num)
private theorem exists_760 (hp : Nat.Prime 760) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 760 :=
  absurd hp (by norm_num)
private theorem exists_761 (hp : Nat.Prime 761) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 761 :=
  ⟨11, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (hp : Nat.Prime 762) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 762 :=
  absurd hp (by norm_num)
private theorem exists_763 (hp : Nat.Prime 763) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 763 :=
  absurd hp (by norm_num)
private theorem exists_764 (hp : Nat.Prime 764) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 764 :=
  absurd hp (by norm_num)
private theorem exists_765 (hp : Nat.Prime 765) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 765 :=
  absurd hp (by norm_num)
private theorem exists_766 (hp : Nat.Prime 766) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 766 :=
  absurd hp (by norm_num)
private theorem exists_767 (hp : Nat.Prime 767) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 767 :=
  absurd hp (by norm_num)
private theorem exists_768 (hp : Nat.Prime 768) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 768 :=
  absurd hp (by norm_num)
private theorem exists_769 (hp : Nat.Prime 769) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 769 :=
  ⟨7, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (hp : Nat.Prime 770) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 770 :=
  absurd hp (by norm_num)
private theorem exists_771 (hp : Nat.Prime 771) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 771 :=
  absurd hp (by norm_num)
private theorem exists_772 (hp : Nat.Prime 772) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 772 :=
  absurd hp (by norm_num)
private theorem exists_773 (hp : Nat.Prime 773) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 773 :=
  ⟨3, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (hp : Nat.Prime 774) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 774 :=
  absurd hp (by norm_num)
private theorem exists_775 (hp : Nat.Prime 775) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 775 :=
  absurd hp (by norm_num)
private theorem exists_776 (hp : Nat.Prime 776) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 776 :=
  absurd hp (by norm_num)
private theorem exists_777 (hp : Nat.Prime 777) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 777 :=
  absurd hp (by norm_num)
private theorem exists_778 (hp : Nat.Prime 778) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 778 :=
  absurd hp (by norm_num)
private theorem exists_779 (hp : Nat.Prime 779) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 779 :=
  absurd hp (by norm_num)
private theorem exists_780 (hp : Nat.Prime 780) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 780 :=
  absurd hp (by norm_num)
private theorem exists_781 (hp : Nat.Prime 781) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 781 :=
  absurd hp (by norm_num)
private theorem exists_782 (hp : Nat.Prime 782) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 782 :=
  absurd hp (by norm_num)
private theorem exists_783 (hp : Nat.Prime 783) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 783 :=
  absurd hp (by norm_num)
private theorem exists_784 (hp : Nat.Prime 784) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 784 :=
  absurd hp (by norm_num)
private theorem exists_785 (hp : Nat.Prime 785) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 785 :=
  absurd hp (by norm_num)
private theorem exists_786 (hp : Nat.Prime 786) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 786 :=
  absurd hp (by norm_num)
private theorem exists_787 (hp : Nat.Prime 787) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 787 :=
  ⟨3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (hp : Nat.Prime 788) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 788 :=
  absurd hp (by norm_num)
private theorem exists_789 (hp : Nat.Prime 789) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 789 :=
  absurd hp (by norm_num)
private theorem exists_790 (hp : Nat.Prime 790) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 790 :=
  absurd hp (by norm_num)
private theorem exists_791 (hp : Nat.Prime 791) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 791 :=
  absurd hp (by norm_num)
private theorem exists_792 (hp : Nat.Prime 792) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 792 :=
  absurd hp (by norm_num)
private theorem exists_793 (hp : Nat.Prime 793) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 793 :=
  absurd hp (by norm_num)
private theorem exists_794 (hp : Nat.Prime 794) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 794 :=
  absurd hp (by norm_num)
private theorem exists_795 (hp : Nat.Prime 795) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 795 :=
  absurd hp (by norm_num)
private theorem exists_796 (hp : Nat.Prime 796) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 796 :=
  absurd hp (by norm_num)
private theorem exists_797 (hp : Nat.Prime 797) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 797 :=
  ⟨11, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (hp : Nat.Prime 798) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 798 :=
  absurd hp (by norm_num)
private theorem exists_799 (hp : Nat.Prime 799) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 799 :=
  absurd hp (by norm_num)
private theorem exists_800 (hp : Nat.Prime 800) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 800 :=
  absurd hp (by norm_num)
private theorem exists_801 (hp : Nat.Prime 801) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 801 :=
  absurd hp (by norm_num)
private theorem exists_802 (hp : Nat.Prime 802) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 802 :=
  absurd hp (by norm_num)
private theorem exists_803 (hp : Nat.Prime 803) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 803 :=
  absurd hp (by norm_num)
private theorem exists_804 (hp : Nat.Prime 804) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 804 :=
  absurd hp (by norm_num)
private theorem exists_805 (hp : Nat.Prime 805) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 805 :=
  absurd hp (by norm_num)
private theorem exists_806 (hp : Nat.Prime 806) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 806 :=
  absurd hp (by norm_num)
private theorem exists_807 (hp : Nat.Prime 807) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 807 :=
  absurd hp (by norm_num)
private theorem exists_808 (hp : Nat.Prime 808) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 808 :=
  absurd hp (by norm_num)
private theorem exists_809 (hp : Nat.Prime 809) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 809 :=
  ⟨5, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (hp : Nat.Prime 810) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 810 :=
  absurd hp (by norm_num)
private theorem exists_811 (hp : Nat.Prime 811) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 811 :=
  ⟨3, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hp : Nat.Prime 812) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 812 :=
  absurd hp (by norm_num)
private theorem exists_813 (hp : Nat.Prime 813) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 813 :=
  absurd hp (by norm_num)
private theorem exists_814 (hp : Nat.Prime 814) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 814 :=
  absurd hp (by norm_num)
private theorem exists_815 (hp : Nat.Prime 815) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 815 :=
  absurd hp (by norm_num)
private theorem exists_816 (hp : Nat.Prime 816) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 816 :=
  absurd hp (by norm_num)
private theorem exists_817 (hp : Nat.Prime 817) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 817 :=
  absurd hp (by norm_num)
private theorem exists_818 (hp : Nat.Prime 818) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 818 :=
  absurd hp (by norm_num)
private theorem exists_819 (hp : Nat.Prime 819) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 819 :=
  absurd hp (by norm_num)
private theorem exists_820 (hp : Nat.Prime 820) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 820 :=
  absurd hp (by norm_num)
private theorem exists_821 (hp : Nat.Prime 821) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 821 :=
  ⟨5, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (hp : Nat.Prime 822) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 822 :=
  absurd hp (by norm_num)
private theorem exists_823 (hp : Nat.Prime 823) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 823 :=
  ⟨19, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hp : Nat.Prime 824) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 824 :=
  absurd hp (by norm_num)
private theorem exists_825 (hp : Nat.Prime 825) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 825 :=
  absurd hp (by norm_num)
private theorem exists_826 (hp : Nat.Prime 826) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 826 :=
  absurd hp (by norm_num)
private theorem exists_827 (hp : Nat.Prime 827) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 827 :=
  ⟨17, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (hp : Nat.Prime 828) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 828 :=
  absurd hp (by norm_num)
private theorem exists_829 (hp : Nat.Prime 829) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 829 :=
  ⟨31, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hp : Nat.Prime 830) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 830 :=
  absurd hp (by norm_num)
private theorem exists_831 (hp : Nat.Prime 831) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 831 :=
  absurd hp (by norm_num)
private theorem exists_832 (hp : Nat.Prime 832) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 832 :=
  absurd hp (by norm_num)
private theorem exists_833 (hp : Nat.Prime 833) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 833 :=
  absurd hp (by norm_num)
private theorem exists_834 (hp : Nat.Prime 834) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 834 :=
  absurd hp (by norm_num)
private theorem exists_835 (hp : Nat.Prime 835) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 835 :=
  absurd hp (by norm_num)
private theorem exists_836 (hp : Nat.Prime 836) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 836 :=
  absurd hp (by norm_num)
private theorem exists_837 (hp : Nat.Prime 837) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 837 :=
  absurd hp (by norm_num)
private theorem exists_838 (hp : Nat.Prime 838) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 838 :=
  absurd hp (by norm_num)
private theorem exists_839 (hp : Nat.Prime 839) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 839 :=
  ⟨11, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hp : Nat.Prime 840) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 840 :=
  absurd hp (by norm_num)
private theorem exists_841 (hp : Nat.Prime 841) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 841 :=
  absurd hp (by norm_num)
private theorem exists_842 (hp : Nat.Prime 842) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 842 :=
  absurd hp (by norm_num)
private theorem exists_843 (hp : Nat.Prime 843) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 843 :=
  absurd hp (by norm_num)
private theorem exists_844 (hp : Nat.Prime 844) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 844 :=
  absurd hp (by norm_num)
private theorem exists_845 (hp : Nat.Prime 845) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 845 :=
  absurd hp (by norm_num)
private theorem exists_846 (hp : Nat.Prime 846) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 846 :=
  absurd hp (by norm_num)
private theorem exists_847 (hp : Nat.Prime 847) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 847 :=
  absurd hp (by norm_num)
private theorem exists_848 (hp : Nat.Prime 848) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 848 :=
  absurd hp (by norm_num)
private theorem exists_849 (hp : Nat.Prime 849) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 849 :=
  absurd hp (by norm_num)
private theorem exists_850 (hp : Nat.Prime 850) : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * 850 :=
  absurd hp (by norm_num)

private theorem block_701_725 (p : ℕ) (hlo : 701 ≤ p) (hhi : p ≤ 725) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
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
  · exact exists_722 h0
  · exact exists_723 h0
  · exact exists_724 h0
  · exact exists_725 h0
private theorem block_726_750 (p : ℕ) (hlo : 726 ≤ p) (hhi : p ≤ 750) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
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
  · exact exists_747 h0
  · exact exists_748 h0
  · exact exists_749 h0
  · exact exists_750 h0
private theorem block_751_775 (p : ℕ) (hlo : 751 ≤ p) (hhi : p ≤ 775) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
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
  · exact exists_772 h0
  · exact exists_773 h0
  · exact exists_774 h0
  · exact exists_775 h0
private theorem block_776_800 (p : ℕ) (hlo : 776 ≤ p) (hhi : p ≤ 800) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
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
  · exact exists_792 h0
  · exact exists_793 h0
  · exact exists_794 h0
  · exact exists_795 h0
  · exact exists_796 h0
  · exact exists_797 h0
  · exact exists_798 h0
  · exact exists_799 h0
  · exact exists_800 h0
private theorem block_801_825 (p : ℕ) (hlo : 801 ≤ p) (hhi : p ≤ 825) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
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
  · exact exists_817 h0
  · exact exists_818 h0
  · exact exists_819 h0
  · exact exists_820 h0
  · exact exists_821 h0
  · exact exists_822 h0
  · exact exists_823 h0
  · exact exists_824 h0
  · exact exists_825 h0
private theorem block_826_850 (p : ℕ) (hlo : 826 ≤ p) (hhi : p ≤ 850) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  interval_cases p
  · exact exists_826 h0
  · exact exists_827 h0
  · exact exists_828 h0
  · exact exists_829 h0
  · exact exists_830 h0
  · exact exists_831 h0
  · exact exists_832 h0
  · exact exists_833 h0
  · exact exists_834 h0
  · exact exists_835 h0
  · exact exists_836 h0
  · exact exists_837 h0
  · exact exists_838 h0
  · exact exists_839 h0
  · exact exists_840 h0
  · exact exists_841 h0
  · exact exists_842 h0
  · exact exists_843 h0
  · exact exists_844 h0
  · exact exists_845 h0
  · exact exists_846 h0
  · exact exists_847 h0
  · exact exists_848 h0
  · exact exists_849 h0
  · exact exists_850 h0

private theorem of_range (p : ℕ) (hlo : 701 ≤ p) (hN : p ≤ 850) (h0 : Nat.Prime p) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p := by
  rcases Nat.lt_or_ge p 726 with h726 | h726
  · exact block_701_725 p hlo (Nat.lt_succ_iff.mp h726) h0
  rcases Nat.lt_or_ge p 751 with h751 | h751
  · exact block_726_750 p h726 (Nat.lt_succ_iff.mp h751) h0
  rcases Nat.lt_or_ge p 776 with h776 | h776
  · exact block_751_775 p h751 (Nat.lt_succ_iff.mp h776) h0
  rcases Nat.lt_or_ge p 801 with h801 | h801
  · exact block_776_800 p h776 (Nat.lt_succ_iff.mp h801) h0
  rcases Nat.lt_or_ge p 826 with h826 | h826
  · exact block_801_825 p h801 (Nat.lt_succ_iff.mp h826) h0
  exact block_826_850 p h826 hN h0

def H1 : Prop := ∀ p : ℕ, 700 < p → p ≤ 850 → Nat.Prime p → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

def H2 : Prop := ∀ p : ℕ, 850 < p → Nat.Prime p → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a < b ∧ a + b = 2 * p

theorem H1_holds : H1 := by
  intro p hlo hhi h0
  have hl : 701 ≤ p := by omega
  exact of_range p hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a196935_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo a0
  by_cases hle : p ≤ 850
  · exact h1 p hlo hle a0
  · exact h2 p (by omega) a0

end OMA.R_oeis_a196935_R1_H1_R1_H2_R1_H2_R1_H2_R1

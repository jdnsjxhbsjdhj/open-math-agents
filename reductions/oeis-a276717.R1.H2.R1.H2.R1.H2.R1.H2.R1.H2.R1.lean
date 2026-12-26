import OMAReductions.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a276717.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 870 (cases in [721, 870]). -/

namespace OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_721 (_h2 : 2 < 721) (_hne : 721 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 721 ^ 2 :=
  ⟨518113, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_722 (_h2 : 2 < 722) (_hne : 722 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 722 ^ 2 :=
  ⟨516371, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_723 (_h2 : 2 < 723) (_hne : 723 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 723 ^ 2 :=
  ⟨500777, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_724 (_h2 : 2 < 724) (_hne : 724 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 724 ^ 2 :=
  ⟨1447, 723, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_725 (_h2 : 2 < 725) (_hne : 725 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 725 ^ 2 :=
  ⟨525409, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_726 (_h2 : 2 < 726) (_hne : 726 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 726 ^ 2 :=
  ⟨1451, 725, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_727 (_h2 : 2 < 727) (_hne : 727 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 727 ^ 2 :=
  ⟨1453, 726, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_728 (_h2 : 2 < 728) (_hne : 728 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 728 ^ 2 :=
  ⟨529957, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_729 (_h2 : 2 < 729) (_hne : 729 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 729 ^ 2 :=
  ⟨19441, 80, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 (_h2 : 2 < 730) (_hne : 730 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 730 ^ 2 :=
  ⟨1459, 729, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_731 (_h2 : 2 < 731) (_hne : 731 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 731 ^ 2 :=
  ⟨532633, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_732 (_h2 : 2 < 732) (_hne : 732 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 732 ^ 2 :=
  ⟨535481, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_733 (_h2 : 2 < 733) (_hne : 733 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 733 ^ 2 :=
  ⟨537281, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_734 (_h2 : 2 < 734) (_hne : 734 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 734 ^ 2 :=
  ⟨502819, 33, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_735 (_h2 : 2 < 735) (_hne : 735 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 735 ^ 2 :=
  ⟨540217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_736 (_h2 : 2 < 736) (_hne : 736 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 736 ^ 2 :=
  ⟨1471, 735, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_737 (_h2 : 2 < 737) (_hne : 737 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 737 ^ 2 :=
  ⟨543161, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 (_h2 : 2 < 738) (_hne : 738 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 738 ^ 2 :=
  ⟨543313, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_739 (_h2 : 2 < 739) (_hne : 739 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 739 ^ 2 :=
  ⟨545609, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_740 (_h2 : 2 < 740) (_hne : 740 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 740 ^ 2 :=
  ⟨542687, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_741 (_h2 : 2 < 741) (_hne : 741 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 741 ^ 2 :=
  ⟨1481, 740, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_742 (_h2 : 2 < 742) (_hne : 742 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 742 ^ 2 :=
  ⟨1483, 741, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_743 (_h2 : 2 < 743) (_hne : 743 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 743 ^ 2 :=
  ⟨534473, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_744 (_h2 : 2 < 744) (_hne : 744 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 744 ^ 2 :=
  ⟨1487, 743, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_745 (_h2 : 2 < 745) (_hne : 745 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 745 ^ 2 :=
  ⟨1489, 744, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_746 (_h2 : 2 < 746) (_hne : 746 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 746 ^ 2 :=
  ⟨553141, 15, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_747 (_h2 : 2 < 747) (_hne : 747 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 747 ^ 2 :=
  ⟨1493, 746, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_748 (_h2 : 2 < 748) (_hne : 748 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 748 ^ 2 :=
  ⟨455681, 47, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_749 (_h2 : 2 < 749) (_hne : 749 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 749 ^ 2 :=
  ⟨560489, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_750 (_h2 : 2 < 750) (_hne : 750 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 750 ^ 2 :=
  ⟨1499, 749, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_751 (_h2 : 2 < 751) (_hne : 751 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 751 ^ 2 :=
  ⟨563489, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_752 (_h2 : 2 < 752) (_hne : 752 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 752 ^ 2 :=
  ⟨565379, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 (_h2 : 2 < 753) (_hne : 753 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 753 ^ 2 :=
  ⟨545057, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 (_h2 : 2 < 754) (_hne : 754 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 754 ^ 2 :=
  ⟨568391, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 (_h2 : 2 < 755) (_hne : 755 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 755 ^ 2 :=
  ⟨569809, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 (_h2 : 2 < 756) (_hne : 756 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 756 ^ 2 :=
  ⟨1511, 755, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 (_h2 : 2 < 757) (_hne : 757 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 757 ^ 2 :=
  ⟨572833, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 (_h2 : 2 < 758) (_hne : 758 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 758 ^ 2 :=
  ⟨574439, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 (_h2 : 2 < 759) (_hne : 759 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 759 ^ 2 :=
  ⟨554129, 28, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 (_h2 : 2 < 760) (_hne : 760 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 760 ^ 2 :=
  ⟨577573, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 (_h2 : 2 < 761) (_hne : 761 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 761 ^ 2 :=
  ⟨579113, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 (_h2 : 2 < 762) (_hne : 762 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 762 ^ 2 :=
  ⟨1523, 761, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 (_h2 : 2 < 763) (_hne : 763 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 763 ^ 2 :=
  ⟨582161, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 (_h2 : 2 < 764) (_hne : 764 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 764 ^ 2 :=
  ⟨583669, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 (_h2 : 2 < 765) (_hne : 765 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 765 ^ 2 :=
  ⟨585217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 (_h2 : 2 < 766) (_hne : 766 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 766 ^ 2 :=
  ⟨1531, 765, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 (_h2 : 2 < 767) (_hne : 767 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 767 ^ 2 :=
  ⟨588073, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 (_h2 : 2 < 768) (_hne : 768 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 768 ^ 2 :=
  ⟨589481, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 (_h2 : 2 < 769) (_hne : 769 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 769 ^ 2 :=
  ⟨577537, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 (_h2 : 2 < 770) (_hne : 770 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 770 ^ 2 :=
  ⟨592873, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 (_h2 : 2 < 771) (_hne : 771 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 771 ^ 2 :=
  ⟨453833, 52, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 (_h2 : 2 < 772) (_hne : 772 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 772 ^ 2 :=
  ⟨1543, 771, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 (_h2 : 2 < 773) (_hne : 773 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 773 ^ 2 :=
  ⟨597521, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 (_h2 : 2 < 774) (_hne : 774 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 774 ^ 2 :=
  ⟨596879, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 (_h2 : 2 < 775) (_hne : 775 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 775 ^ 2 :=
  ⟨1549, 774, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 (_h2 : 2 < 776) (_hne : 776 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 776 ^ 2 :=
  ⟨597263, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 (_h2 : 2 < 777) (_hne : 777 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 777 ^ 2 :=
  ⟨1553, 776, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 (_h2 : 2 < 778) (_hne : 778 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 778 ^ 2 :=
  ⟨605257, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 (_h2 : 2 < 779) (_hne : 779 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 779 ^ 2 :=
  ⟨606833, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 (_h2 : 2 < 780) (_hne : 780 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 780 ^ 2 :=
  ⟨1559, 779, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 (_h2 : 2 < 781) (_hne : 781 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 781 ^ 2 :=
  ⟨601961, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 (_h2 : 2 < 782) (_hne : 782 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 782 ^ 2 :=
  ⟨611497, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 (_h2 : 2 < 783) (_hne : 783 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 783 ^ 2 :=
  ⟨595513, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 (_h2 : 2 < 784) (_hne : 784 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 784 ^ 2 :=
  ⟨1567, 783, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 (_h2 : 2 < 785) (_hne : 785 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 785 ^ 2 :=
  ⟨602401, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 (_h2 : 2 < 786) (_hne : 786 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 786 ^ 2 :=
  ⟨1571, 785, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 (_h2 : 2 < 787) (_hne : 787 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 787 ^ 2 :=
  ⟨618857, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 (_h2 : 2 < 788) (_hne : 788 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 788 ^ 2 :=
  ⟨619613, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 (_h2 : 2 < 789) (_hne : 789 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 789 ^ 2 :=
  ⟨622513, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 (_h2 : 2 < 790) (_hne : 790 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 790 ^ 2 :=
  ⟨1579, 789, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 (_h2 : 2 < 791) (_hne : 791 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 791 ^ 2 :=
  ⟨625169, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 (_h2 : 2 < 792) (_hne : 792 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 792 ^ 2 :=
  ⟨1583, 791, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 (_h2 : 2 < 793) (_hne : 793 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 793 ^ 2 :=
  ⟨628841, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 (_h2 : 2 < 794) (_hne : 794 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 794 ^ 2 :=
  ⟨618269, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 (_h2 : 2 < 795) (_hne : 795 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 795 ^ 2 :=
  ⟨631513, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 (_h2 : 2 < 796) (_hne : 796 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 796 ^ 2 :=
  ⟨609227, 29, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 (_h2 : 2 < 797) (_hne : 797 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 797 ^ 2 :=
  ⟨459593, 56, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 (_h2 : 2 < 798) (_hne : 798 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 798 ^ 2 :=
  ⟨567883, 41, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 (_h2 : 2 < 799) (_hne : 799 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 799 ^ 2 :=
  ⟨1597, 798, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 (_h2 : 2 < 800) (_hne : 800 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 800 ^ 2 :=
  ⟨638669, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 (_h2 : 2 < 801) (_hne : 801 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 801 ^ 2 :=
  ⟨1601, 800, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 (_h2 : 2 < 802) (_hne : 802 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 802 ^ 2 :=
  ⟨641873, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (_h2 : 2 < 803) (_hne : 803 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 803 ^ 2 :=
  ⟨644801, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (_h2 : 2 < 804) (_hne : 804 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 804 ^ 2 :=
  ⟨1607, 803, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 (_h2 : 2 < 805) (_hne : 805 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 805 ^ 2 :=
  ⟨1609, 804, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (_h2 : 2 < 806) (_hne : 806 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 806 ^ 2 :=
  ⟨649511, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (_h2 : 2 < 807) (_hne : 807 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 807 ^ 2 :=
  ⟨1613, 806, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (_h2 : 2 < 808) (_hne : 808 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 808 ^ 2 :=
  ⟨652837, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (_h2 : 2 < 809) (_hne : 809 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 809 ^ 2 :=
  ⟨653969, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 (_h2 : 2 < 810) (_hne : 810 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 810 ^ 2 :=
  ⟨1619, 809, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (_h2 : 2 < 811) (_hne : 811 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 811 ^ 2 :=
  ⟨1621, 810, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (_h2 : 2 < 812) (_hne : 812 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 812 ^ 2 :=
  ⟨659317, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (_h2 : 2 < 813) (_hne : 813 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 813 ^ 2 :=
  ⟨652969, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (_h2 : 2 < 814) (_hne : 814 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 814 ^ 2 :=
  ⟨1627, 813, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (_h2 : 2 < 815) (_hne : 815 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 815 ^ 2 :=
  ⟨664009, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (_h2 : 2 < 816) (_hne : 816 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 816 ^ 2 :=
  ⟨663659, 13, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (_h2 : 2 < 817) (_hne : 817 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 817 ^ 2 :=
  ⟨667273, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 (_h2 : 2 < 818) (_hne : 818 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 818 ^ 2 :=
  ⟨668999, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (_h2 : 2 < 819) (_hne : 819 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 819 ^ 2 :=
  ⟨1637, 818, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (_h2 : 2 < 820) (_hne : 820 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 820 ^ 2 :=
  ⟨667487, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (_h2 : 2 < 821) (_hne : 821 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 821 ^ 2 :=
  ⟨673529, 8, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 (_h2 : 2 < 822) (_hne : 822 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 822 ^ 2 :=
  ⟨675559, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (_h2 : 2 < 823) (_hne : 823 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 823 ^ 2 :=
  ⟨677321, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (_h2 : 2 < 824) (_hne : 824 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 824 ^ 2 :=
  ⟨678949, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (_h2 : 2 < 825) (_hne : 825 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 825 ^ 2 :=
  ⟨663049, 26, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 (_h2 : 2 < 826) (_hne : 826 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 826 ^ 2 :=
  ⟨682151, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (_h2 : 2 < 827) (_hne : 827 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 827 ^ 2 :=
  ⟨683713, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 (_h2 : 2 < 828) (_hne : 828 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 828 ^ 2 :=
  ⟨685459, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (_h2 : 2 < 829) (_hne : 829 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 829 ^ 2 :=
  ⟨1657, 828, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (_h2 : 2 < 830) (_hne : 830 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 830 ^ 2 :=
  ⟨679639, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (_h2 : 2 < 831) (_hne : 831 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 831 ^ 2 :=
  ⟨690553, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 (_h2 : 2 < 832) (_hne : 832 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 832 ^ 2 :=
  ⟨1663, 831, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (_h2 : 2 < 833) (_hne : 833 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 833 ^ 2 :=
  ⟨693881, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (_h2 : 2 < 834) (_hne : 834 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 834 ^ 2 :=
  ⟨1667, 833, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 (_h2 : 2 < 835) (_hne : 835 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 835 ^ 2 :=
  ⟨1669, 834, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (_h2 : 2 < 836) (_hne : 836 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 836 ^ 2 :=
  ⟨686729, 23, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (_h2 : 2 < 837) (_hne : 837 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 837 ^ 2 :=
  ⟨700561, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (_h2 : 2 < 838) (_hne : 838 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 838 ^ 2 :=
  ⟨692983, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (_h2 : 2 < 839) (_hne : 839 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 839 ^ 2 :=
  ⟨702193, 12, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (_h2 : 2 < 840) (_hne : 840 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 840 ^ 2 :=
  ⟨704269, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (_h2 : 2 < 841) (_hne : 841 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 841 ^ 2 :=
  ⟨549817, 54, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (_h2 : 2 < 842) (_hne : 842 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 842 ^ 2 :=
  ⟨708937, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (_h2 : 2 < 843) (_hne : 843 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 843 ^ 2 :=
  ⟨710641, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (_h2 : 2 < 844) (_hne : 844 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 844 ^ 2 :=
  ⟨527143, 57, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (_h2 : 2 < 845) (_hne : 845 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 845 ^ 2 :=
  ⟨700201, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 (_h2 : 2 < 846) (_hne : 846 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 846 ^ 2 :=
  ⟨715373, 7, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (_h2 : 2 < 847) (_hne : 847 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 847 ^ 2 :=
  ⟨1693, 846, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (_h2 : 2 < 848) (_hne : 848 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 848 ^ 2 :=
  ⟨709843, 21, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (_h2 : 2 < 849) (_hne : 849 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 849 ^ 2 :=
  ⟨1697, 848, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 (_h2 : 2 < 850) (_hne : 850 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 850 ^ 2 :=
  ⟨1699, 849, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (_h2 : 2 < 851) (_hne : 851 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 851 ^ 2 :=
  ⟨710377, 24, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 (_h2 : 2 < 852) (_hne : 852 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 852 ^ 2 :=
  ⟨724573, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (_h2 : 2 < 853) (_hne : 853 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 853 ^ 2 :=
  ⟨727577, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (_h2 : 2 < 854) (_hne : 854 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 854 ^ 2 :=
  ⟨729191, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (_h2 : 2 < 855) (_hne : 855 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 855 ^ 2 :=
  ⟨1709, 854, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (_h2 : 2 < 856) (_hne : 856 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 856 ^ 2 :=
  ⟨732709, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (_h2 : 2 < 857) (_hne : 857 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 857 ^ 2 :=
  ⟨734233, 6, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (_h2 : 2 < 858) (_hne : 858 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 858 ^ 2 :=
  ⟨736039, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (_h2 : 2 < 859) (_hne : 859 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 859 ^ 2 :=
  ⟨737873, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (_h2 : 2 < 860) (_hne : 860 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 860 ^ 2 :=
  ⟨734687, 17, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 (_h2 : 2 < 861) (_hne : 861 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 861 ^ 2 :=
  ⟨1721, 860, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (_h2 : 2 < 862) (_hne : 862 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 862 ^ 2 :=
  ⟨1723, 861, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (_h2 : 2 < 863) (_hne : 863 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 863 ^ 2 :=
  ⟨744761, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (_h2 : 2 < 864) (_hne : 864 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 864 ^ 2 :=
  ⟨746371, 5, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (_h2 : 2 < 865) (_hne : 865 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 865 ^ 2 :=
  ⟨748217, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 (_h2 : 2 < 866) (_hne : 866 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 866 ^ 2 :=
  ⟨658831, 45, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (_h2 : 2 < 867) (_hne : 867 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 867 ^ 2 :=
  ⟨1733, 866, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 (_h2 : 2 < 868) (_hne : 868 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 868 ^ 2 :=
  ⟨752093, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (_h2 : 2 < 869) (_hne : 869 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 869 ^ 2 :=
  ⟨747161, 20, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (_h2 : 2 < 870) (_hne : 870 ≠ 1331) : ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = 870 ^ 2 :=
  ⟨755569, 11, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_721_745 (n : ℕ) (hlo : 721 ≤ n) (hhi : n ≤ 745) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_721 h0 h1
  · exact exists_722 h0 h1
  · exact exists_723 h0 h1
  · exact exists_724 h0 h1
  · exact exists_725 h0 h1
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
private theorem block_746_770 (n : ℕ) (hlo : 746 ≤ n) (hhi : n ≤ 770) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_746 h0 h1
  · exact exists_747 h0 h1
  · exact exists_748 h0 h1
  · exact exists_749 h0 h1
  · exact exists_750 h0 h1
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
private theorem block_771_795 (n : ℕ) (hlo : 771 ≤ n) (hhi : n ≤ 795) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_771 h0 h1
  · exact exists_772 h0 h1
  · exact exists_773 h0 h1
  · exact exists_774 h0 h1
  · exact exists_775 h0 h1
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
private theorem block_796_820 (n : ℕ) (hlo : 796 ≤ n) (hhi : n ≤ 820) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_796 h0 h1
  · exact exists_797 h0 h1
  · exact exists_798 h0 h1
  · exact exists_799 h0 h1
  · exact exists_800 h0 h1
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
private theorem block_821_845 (n : ℕ) (hlo : 821 ≤ n) (hhi : n ≤ 845) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_821 h0 h1
  · exact exists_822 h0 h1
  · exact exists_823 h0 h1
  · exact exists_824 h0 h1
  · exact exists_825 h0 h1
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
private theorem block_846_870 (n : ℕ) (hlo : 846 ≤ n) (hhi : n ≤ 870) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  interval_cases n
  · exact exists_846 h0 h1
  · exact exists_847 h0 h1
  · exact exists_848 h0 h1
  · exact exists_849 h0 h1
  · exact exists_850 h0 h1
  · exact exists_851 h0 h1
  · exact exists_852 h0 h1
  · exact exists_853 h0 h1
  · exact exists_854 h0 h1
  · exact exists_855 h0 h1
  · exact exists_856 h0 h1
  · exact exists_857 h0 h1
  · exact exists_858 h0 h1
  · exact exists_859 h0 h1
  · exact exists_860 h0 h1
  · exact exists_861 h0 h1
  · exact exists_862 h0 h1
  · exact exists_863 h0 h1
  · exact exists_864 h0 h1
  · exact exists_865 h0 h1
  · exact exists_866 h0 h1
  · exact exists_867 h0 h1
  · exact exists_868 h0 h1
  · exact exists_869 h0 h1
  · exact exists_870 h0 h1

private theorem of_range (n : ℕ) (hlo : 721 ≤ n) (hN : n ≤ 870) (h0 : 2 < n) (h1 : n ≠ 1331) :
    ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  rcases Nat.lt_or_ge n 746 with h746 | h746
  · exact block_721_745 n hlo (Nat.lt_succ_iff.mp h746) h0 h1
  rcases Nat.lt_or_ge n 771 with h771 | h771
  · exact block_746_770 n h746 (Nat.lt_succ_iff.mp h771) h0 h1
  rcases Nat.lt_or_ge n 796 with h796 | h796
  · exact block_771_795 n h771 (Nat.lt_succ_iff.mp h796) h0 h1
  rcases Nat.lt_or_ge n 821 with h821 | h821
  · exact block_796_820 n h796 (Nat.lt_succ_iff.mp h821) h0 h1
  rcases Nat.lt_or_ge n 846 with h846 | h846
  · exact block_821_845 n h821 (Nat.lt_succ_iff.mp h846) h0 h1
  exact block_846_870 n h846 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 720 < n → n ≤ 870 → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

def H2 : Prop := ∀ n : ℕ, 870 < n → 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 721 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 870
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a276717_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

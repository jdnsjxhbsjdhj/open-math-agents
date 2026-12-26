import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at k = 901 (cases in [752, 901]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_752 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 752 :=
  ⟨3, 748, by norm_num, by norm_num, by norm_num⟩
private theorem exists_753 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 753 :=
  ⟨6, 746, by norm_num, by norm_num, by norm_num⟩
private theorem exists_754 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 754 :=
  ⟨1, 752, by norm_num, by norm_num, by norm_num⟩
private theorem exists_755 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 755 :=
  ⟨1, 753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_756 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 756 :=
  ⟨2, 753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_757 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 757 :=
  ⟨3, 753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_758 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 758 :=
  ⟨5, 752, by norm_num, by norm_num, by norm_num⟩
private theorem exists_759 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 759 :=
  ⟨1, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_760 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 760 :=
  ⟨2, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_761 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 761 :=
  ⟨3, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_762 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 762 :=
  ⟨13, 748, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 763 :=
  ⟨5, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 764 :=
  ⟨6, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 765 :=
  ⟨1, 763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 766 :=
  ⟨2, 763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 767 :=
  ⟨3, 763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 768 :=
  ⟨10, 757, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 769 :=
  ⟨5, 763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 770 :=
  ⟨6, 763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 771 :=
  ⟨7, 763, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 772 :=
  ⟨18, 753, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 773 :=
  ⟨26, 746, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 774 :=
  ⟨1, 772, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 775 :=
  ⟨1, 773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 776 :=
  ⟨1, 774, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 777 :=
  ⟨2, 774, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 778 :=
  ⟨3, 774, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 779 :=
  ⟨5, 773, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 780 :=
  ⟨1, 778, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 781 :=
  ⟨1, 779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 782 :=
  ⟨2, 779, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 783 :=
  ⟨1, 781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 784 :=
  ⟨2, 781, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 785 :=
  ⟨1, 783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 786 :=
  ⟨2, 783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 787 :=
  ⟨3, 783, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 788 :=
  ⟨1, 786, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 789 :=
  ⟨2, 786, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 790 :=
  ⟨1, 788, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 791 :=
  ⟨2, 788, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 792 :=
  ⟨3, 788, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 793 :=
  ⟨1, 791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 794 :=
  ⟨2, 791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 795 :=
  ⟨3, 791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 796 :=
  ⟨7, 788, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 797 :=
  ⟨5, 791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 798 :=
  ⟨6, 791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 799 :=
  ⟨1, 797, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 800 :=
  ⟨1, 798, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 801 :=
  ⟨1, 799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 802 :=
  ⟨2, 799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 803 :=
  ⟨3, 799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 804 :=
  ⟨1, 802, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 805 :=
  ⟨2, 802, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 806 :=
  ⟨3, 802, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 807 :=
  ⟨7, 799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 808 :=
  ⟨5, 802, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 809 :=
  ⟨6, 802, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 810 :=
  ⟨7, 802, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 811 :=
  ⟨11, 799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 812 :=
  ⟨12, 799, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 813 :=
  ⟨1, 811, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 814 :=
  ⟨1, 812, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 815 :=
  ⟨2, 812, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 816 :=
  ⟨1, 814, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 817 :=
  ⟨2, 814, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 818 :=
  ⟨3, 814, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 819 :=
  ⟨6, 812, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 820 :=
  ⟨5, 814, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 821 :=
  ⟨1, 819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 822 :=
  ⟨2, 819, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 823 :=
  ⟨1, 821, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 824 :=
  ⟨1, 822, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 825 :=
  ⟨1, 823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 826 :=
  ⟨2, 823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 827 :=
  ⟨3, 823, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 828 :=
  ⟨5, 822, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 829 :=
  ⟨1, 827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 830 :=
  ⟨1, 828, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 831 :=
  ⟨2, 828, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 832 :=
  ⟨3, 828, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 833 :=
  ⟨5, 827, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 834 :=
  ⟨5, 828, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 835 :=
  ⟨1, 833, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 836 :=
  ⟨1, 834, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 837 :=
  ⟨2, 834, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 838 :=
  ⟨1, 836, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 839 :=
  ⟨2, 836, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 840 :=
  ⟨3, 836, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 841 :=
  ⟨1, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 842 :=
  ⟨2, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 843 :=
  ⟨1, 841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 844 :=
  ⟨2, 841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 845 :=
  ⟨3, 841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 846 :=
  ⟨6, 839, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 847 :=
  ⟨5, 841, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 848 :=
  ⟨1, 846, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 849 :=
  ⟨1, 847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 850 :=
  ⟨2, 847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 851 :=
  ⟨1, 849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 852 :=
  ⟨2, 849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 853 :=
  ⟨3, 849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 854 :=
  ⟨6, 847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 855 :=
  ⟨5, 849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 856 :=
  ⟨6, 849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 857 :=
  ⟨7, 849, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 858 :=
  ⟨10, 847, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 859 :=
  ⟨1, 857, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 860 :=
  ⟨1, 858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 861 :=
  ⟨2, 858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 862 :=
  ⟨3, 858, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 863 :=
  ⟨1, 861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 864 :=
  ⟨2, 861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 865 :=
  ⟨3, 861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 866 :=
  ⟨1, 864, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 867 :=
  ⟨2, 864, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 868 :=
  ⟨3, 864, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 869 :=
  ⟨7, 861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 870 :=
  ⟨5, 864, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 871 :=
  ⟨6, 864, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 872 :=
  ⟨7, 864, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 873 :=
  ⟨1, 871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 874 :=
  ⟨1, 872, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 875 :=
  ⟨2, 872, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 876 :=
  ⟨3, 872, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 877 :=
  ⟨5, 871, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 878 :=
  ⟨1, 876, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 879 :=
  ⟨2, 876, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 880 :=
  ⟨1, 878, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 881 :=
  ⟨1, 879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 882 :=
  ⟨2, 879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 883 :=
  ⟨3, 879, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 884 :=
  ⟨1, 882, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 885 :=
  ⟨1, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 886 :=
  ⟨1, 884, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 887 :=
  ⟨2, 884, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 888 :=
  ⟨3, 884, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 889 :=
  ⟨5, 883, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 890 :=
  ⟨1, 888, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 891 :=
  ⟨2, 888, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 892 :=
  ⟨3, 888, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 893 :=
  ⟨1, 891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 894 :=
  ⟨2, 891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 895 :=
  ⟨3, 891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 896 :=
  ⟨7, 888, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 897 :=
  ⟨5, 891, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 898 :=
  ⟨1, 896, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 899 :=
  ⟨1, 897, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 900 :=
  ⟨1, 898, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 901 :=
  ⟨1, 899, by norm_num, by norm_num, by norm_num⟩

private theorem block_752_776 (k : ℕ) (hlo : 752 ≤ k) (hhi : k ≤ 776) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_771
  · exact exists_772
  · exact exists_773
  · exact exists_774
  · exact exists_775
  · exact exists_776
private theorem block_777_801 (k : ℕ) (hlo : 777 ≤ k) (hhi : k ≤ 801) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_777
  · exact exists_778
  · exact exists_779
  · exact exists_780
  · exact exists_781
  · exact exists_782
  · exact exists_783
  · exact exists_784
  · exact exists_785
  · exact exists_786
  · exact exists_787
  · exact exists_788
  · exact exists_789
  · exact exists_790
  · exact exists_791
  · exact exists_792
  · exact exists_793
  · exact exists_794
  · exact exists_795
  · exact exists_796
  · exact exists_797
  · exact exists_798
  · exact exists_799
  · exact exists_800
  · exact exists_801
private theorem block_802_826 (k : ℕ) (hlo : 802 ≤ k) (hhi : k ≤ 826) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_802
  · exact exists_803
  · exact exists_804
  · exact exists_805
  · exact exists_806
  · exact exists_807
  · exact exists_808
  · exact exists_809
  · exact exists_810
  · exact exists_811
  · exact exists_812
  · exact exists_813
  · exact exists_814
  · exact exists_815
  · exact exists_816
  · exact exists_817
  · exact exists_818
  · exact exists_819
  · exact exists_820
  · exact exists_821
  · exact exists_822
  · exact exists_823
  · exact exists_824
  · exact exists_825
  · exact exists_826
private theorem block_827_851 (k : ℕ) (hlo : 827 ≤ k) (hhi : k ≤ 851) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_827
  · exact exists_828
  · exact exists_829
  · exact exists_830
  · exact exists_831
  · exact exists_832
  · exact exists_833
  · exact exists_834
  · exact exists_835
  · exact exists_836
  · exact exists_837
  · exact exists_838
  · exact exists_839
  · exact exists_840
  · exact exists_841
  · exact exists_842
  · exact exists_843
  · exact exists_844
  · exact exists_845
  · exact exists_846
  · exact exists_847
  · exact exists_848
  · exact exists_849
  · exact exists_850
  · exact exists_851
private theorem block_852_876 (k : ℕ) (hlo : 852 ≤ k) (hhi : k ≤ 876) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_852
  · exact exists_853
  · exact exists_854
  · exact exists_855
  · exact exists_856
  · exact exists_857
  · exact exists_858
  · exact exists_859
  · exact exists_860
  · exact exists_861
  · exact exists_862
  · exact exists_863
  · exact exists_864
  · exact exists_865
  · exact exists_866
  · exact exists_867
  · exact exists_868
  · exact exists_869
  · exact exists_870
  · exact exists_871
  · exact exists_872
  · exact exists_873
  · exact exists_874
  · exact exists_875
  · exact exists_876
private theorem block_877_901 (k : ℕ) (hlo : 877 ≤ k) (hhi : k ≤ 901) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_877
  · exact exists_878
  · exact exists_879
  · exact exists_880
  · exact exists_881
  · exact exists_882
  · exact exists_883
  · exact exists_884
  · exact exists_885
  · exact exists_886
  · exact exists_887
  · exact exists_888
  · exact exists_889
  · exact exists_890
  · exact exists_891
  · exact exists_892
  · exact exists_893
  · exact exists_894
  · exact exists_895
  · exact exists_896
  · exact exists_897
  · exact exists_898
  · exact exists_899
  · exact exists_900
  · exact exists_901

private theorem of_range (k : ℕ) (hlo : 752 ≤ k) (hN : k ≤ 901) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 777 with h777 | h777
  · exact block_752_776 k hlo (Nat.lt_succ_iff.mp h777)
  rcases Nat.lt_or_ge k 802 with h802 | h802
  · exact block_777_801 k h777 (Nat.lt_succ_iff.mp h802)
  rcases Nat.lt_or_ge k 827 with h827 | h827
  · exact block_802_826 k h802 (Nat.lt_succ_iff.mp h827)
  rcases Nat.lt_or_ge k 852 with h852 | h852
  · exact block_827_851 k h827 (Nat.lt_succ_iff.mp h852)
  rcases Nat.lt_or_ge k 877 with h877 | h877
  · exact block_852_876 k h852 (Nat.lt_succ_iff.mp h877)
  exact block_877_901 k h877 hN

def H1 : Prop := ∀ k : ℕ, 751 < k → k ≤ 901 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 901 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 752 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 901
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

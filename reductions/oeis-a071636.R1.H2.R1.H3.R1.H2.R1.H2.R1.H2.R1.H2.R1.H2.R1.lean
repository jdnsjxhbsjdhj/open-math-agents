import OMAReductions.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a071636.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 911 (cases in [762, 911]). -/

namespace OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_762 : ∃ a ≤ 762, (24 * a + 17).Prime ∧ (24 * (762 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_763 : ∃ a ≤ 763, (24 * a + 17).Prime ∧ (24 * (763 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_764 : ∃ a ≤ 764, (24 * a + 17).Prime ∧ (24 * (764 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_765 : ∃ a ≤ 765, (24 * a + 17).Prime ∧ (24 * (765 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_766 : ∃ a ≤ 766, (24 * a + 17).Prime ∧ (24 * (766 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_767 : ∃ a ≤ 767, (24 * a + 17).Prime ∧ (24 * (767 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_768 : ∃ a ≤ 768, (24 * a + 17).Prime ∧ (24 * (768 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_769 : ∃ a ≤ 769, (24 * a + 17).Prime ∧ (24 * (769 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_770 : ∃ a ≤ 770, (24 * a + 17).Prime ∧ (24 * (770 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_771 : ∃ a ≤ 771, (24 * a + 17).Prime ∧ (24 * (771 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_772 : ∃ a ≤ 772, (24 * a + 17).Prime ∧ (24 * (772 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_773 : ∃ a ≤ 773, (24 * a + 17).Prime ∧ (24 * (773 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_774 : ∃ a ≤ 774, (24 * a + 17).Prime ∧ (24 * (774 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_775 : ∃ a ≤ 775, (24 * a + 17).Prime ∧ (24 * (775 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_776 : ∃ a ≤ 776, (24 * a + 17).Prime ∧ (24 * (776 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_777 : ∃ a ≤ 777, (24 * a + 17).Prime ∧ (24 * (777 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_778 : ∃ a ≤ 778, (24 * a + 17).Prime ∧ (24 * (778 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_779 : ∃ a ≤ 779, (24 * a + 17).Prime ∧ (24 * (779 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_780 : ∃ a ≤ 780, (24 * a + 17).Prime ∧ (24 * (780 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_781 : ∃ a ≤ 781, (24 * a + 17).Prime ∧ (24 * (781 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_782 : ∃ a ≤ 782, (24 * a + 17).Prime ∧ (24 * (782 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_783 : ∃ a ≤ 783, (24 * a + 17).Prime ∧ (24 * (783 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_784 : ∃ a ≤ 784, (24 * a + 17).Prime ∧ (24 * (784 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_785 : ∃ a ≤ 785, (24 * a + 17).Prime ∧ (24 * (785 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_786 : ∃ a ≤ 786, (24 * a + 17).Prime ∧ (24 * (786 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_787 : ∃ a ≤ 787, (24 * a + 17).Prime ∧ (24 * (787 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_788 : ∃ a ≤ 788, (24 * a + 17).Prime ∧ (24 * (788 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_789 : ∃ a ≤ 789, (24 * a + 17).Prime ∧ (24 * (789 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_790 : ∃ a ≤ 790, (24 * a + 17).Prime ∧ (24 * (790 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_791 : ∃ a ≤ 791, (24 * a + 17).Prime ∧ (24 * (791 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_792 : ∃ a ≤ 792, (24 * a + 17).Prime ∧ (24 * (792 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_793 : ∃ a ≤ 793, (24 * a + 17).Prime ∧ (24 * (793 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_794 : ∃ a ≤ 794, (24 * a + 17).Prime ∧ (24 * (794 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_795 : ∃ a ≤ 795, (24 * a + 17).Prime ∧ (24 * (795 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_796 : ∃ a ≤ 796, (24 * a + 17).Prime ∧ (24 * (796 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_797 : ∃ a ≤ 797, (24 * a + 17).Prime ∧ (24 * (797 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_798 : ∃ a ≤ 798, (24 * a + 17).Prime ∧ (24 * (798 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_799 : ∃ a ≤ 799, (24 * a + 17).Prime ∧ (24 * (799 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_800 : ∃ a ≤ 800, (24 * a + 17).Prime ∧ (24 * (800 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_801 : ∃ a ≤ 801, (24 * a + 17).Prime ∧ (24 * (801 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_802 : ∃ a ≤ 802, (24 * a + 17).Prime ∧ (24 * (802 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 : ∃ a ≤ 803, (24 * a + 17).Prime ∧ (24 * (803 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 : ∃ a ≤ 804, (24 * a + 17).Prime ∧ (24 * (804 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_805 : ∃ a ≤ 805, (24 * a + 17).Prime ∧ (24 * (805 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 : ∃ a ≤ 806, (24 * a + 17).Prime ∧ (24 * (806 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 : ∃ a ≤ 807, (24 * a + 17).Prime ∧ (24 * (807 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 : ∃ a ≤ 808, (24 * a + 17).Prime ∧ (24 * (808 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 : ∃ a ≤ 809, (24 * a + 17).Prime ∧ (24 * (809 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_810 : ∃ a ≤ 810, (24 * a + 17).Prime ∧ (24 * (810 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 : ∃ a ≤ 811, (24 * a + 17).Prime ∧ (24 * (811 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 : ∃ a ≤ 812, (24 * a + 17).Prime ∧ (24 * (812 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 : ∃ a ≤ 813, (24 * a + 17).Prime ∧ (24 * (813 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 : ∃ a ≤ 814, (24 * a + 17).Prime ∧ (24 * (814 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 : ∃ a ≤ 815, (24 * a + 17).Prime ∧ (24 * (815 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 : ∃ a ≤ 816, (24 * a + 17).Prime ∧ (24 * (816 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 : ∃ a ≤ 817, (24 * a + 17).Prime ∧ (24 * (817 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_818 : ∃ a ≤ 818, (24 * a + 17).Prime ∧ (24 * (818 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 : ∃ a ≤ 819, (24 * a + 17).Prime ∧ (24 * (819 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 : ∃ a ≤ 820, (24 * a + 17).Prime ∧ (24 * (820 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 : ∃ a ≤ 821, (24 * a + 17).Prime ∧ (24 * (821 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_822 : ∃ a ≤ 822, (24 * a + 17).Prime ∧ (24 * (822 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 : ∃ a ≤ 823, (24 * a + 17).Prime ∧ (24 * (823 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 : ∃ a ≤ 824, (24 * a + 17).Prime ∧ (24 * (824 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 : ∃ a ≤ 825, (24 * a + 17).Prime ∧ (24 * (825 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_826 : ∃ a ≤ 826, (24 * a + 17).Prime ∧ (24 * (826 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 : ∃ a ≤ 827, (24 * a + 17).Prime ∧ (24 * (827 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_828 : ∃ a ≤ 828, (24 * a + 17).Prime ∧ (24 * (828 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 : ∃ a ≤ 829, (24 * a + 17).Prime ∧ (24 * (829 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 : ∃ a ≤ 830, (24 * a + 17).Prime ∧ (24 * (830 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 : ∃ a ≤ 831, (24 * a + 17).Prime ∧ (24 * (831 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_832 : ∃ a ≤ 832, (24 * a + 17).Prime ∧ (24 * (832 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 : ∃ a ≤ 833, (24 * a + 17).Prime ∧ (24 * (833 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 : ∃ a ≤ 834, (24 * a + 17).Prime ∧ (24 * (834 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_835 : ∃ a ≤ 835, (24 * a + 17).Prime ∧ (24 * (835 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 : ∃ a ≤ 836, (24 * a + 17).Prime ∧ (24 * (836 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 : ∃ a ≤ 837, (24 * a + 17).Prime ∧ (24 * (837 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 : ∃ a ≤ 838, (24 * a + 17).Prime ∧ (24 * (838 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 : ∃ a ≤ 839, (24 * a + 17).Prime ∧ (24 * (839 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 : ∃ a ≤ 840, (24 * a + 17).Prime ∧ (24 * (840 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 : ∃ a ≤ 841, (24 * a + 17).Prime ∧ (24 * (841 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 : ∃ a ≤ 842, (24 * a + 17).Prime ∧ (24 * (842 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 : ∃ a ≤ 843, (24 * a + 17).Prime ∧ (24 * (843 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 : ∃ a ≤ 844, (24 * a + 17).Prime ∧ (24 * (844 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 : ∃ a ≤ 845, (24 * a + 17).Prime ∧ (24 * (845 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_846 : ∃ a ≤ 846, (24 * a + 17).Prime ∧ (24 * (846 - a) + 5).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 : ∃ a ≤ 847, (24 * a + 17).Prime ∧ (24 * (847 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 : ∃ a ≤ 848, (24 * a + 17).Prime ∧ (24 * (848 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 : ∃ a ≤ 849, (24 * a + 17).Prime ∧ (24 * (849 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_850 : ∃ a ≤ 850, (24 * a + 17).Prime ∧ (24 * (850 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 : ∃ a ≤ 851, (24 * a + 17).Prime ∧ (24 * (851 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_852 : ∃ a ≤ 852, (24 * a + 17).Prime ∧ (24 * (852 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 : ∃ a ≤ 853, (24 * a + 17).Prime ∧ (24 * (853 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 : ∃ a ≤ 854, (24 * a + 17).Prime ∧ (24 * (854 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 : ∃ a ≤ 855, (24 * a + 17).Prime ∧ (24 * (855 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 : ∃ a ≤ 856, (24 * a + 17).Prime ∧ (24 * (856 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 : ∃ a ≤ 857, (24 * a + 17).Prime ∧ (24 * (857 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 : ∃ a ≤ 858, (24 * a + 17).Prime ∧ (24 * (858 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 : ∃ a ≤ 859, (24 * a + 17).Prime ∧ (24 * (859 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 : ∃ a ≤ 860, (24 * a + 17).Prime ∧ (24 * (860 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_861 : ∃ a ≤ 861, (24 * a + 17).Prime ∧ (24 * (861 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 : ∃ a ≤ 862, (24 * a + 17).Prime ∧ (24 * (862 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 : ∃ a ≤ 863, (24 * a + 17).Prime ∧ (24 * (863 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 : ∃ a ≤ 864, (24 * a + 17).Prime ∧ (24 * (864 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 : ∃ a ≤ 865, (24 * a + 17).Prime ∧ (24 * (865 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_866 : ∃ a ≤ 866, (24 * a + 17).Prime ∧ (24 * (866 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 : ∃ a ≤ 867, (24 * a + 17).Prime ∧ (24 * (867 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_868 : ∃ a ≤ 868, (24 * a + 17).Prime ∧ (24 * (868 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 : ∃ a ≤ 869, (24 * a + 17).Prime ∧ (24 * (869 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 : ∃ a ≤ 870, (24 * a + 17).Prime ∧ (24 * (870 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_871 : ∃ a ≤ 871, (24 * a + 17).Prime ∧ (24 * (871 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_872 : ∃ a ≤ 872, (24 * a + 17).Prime ∧ (24 * (872 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 : ∃ a ≤ 873, (24 * a + 17).Prime ∧ (24 * (873 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 : ∃ a ≤ 874, (24 * a + 17).Prime ∧ (24 * (874 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 : ∃ a ≤ 875, (24 * a + 17).Prime ∧ (24 * (875 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 : ∃ a ≤ 876, (24 * a + 17).Prime ∧ (24 * (876 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 : ∃ a ≤ 877, (24 * a + 17).Prime ∧ (24 * (877 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 : ∃ a ≤ 878, (24 * a + 17).Prime ∧ (24 * (878 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 : ∃ a ≤ 879, (24 * a + 17).Prime ∧ (24 * (879 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_880 : ∃ a ≤ 880, (24 * a + 17).Prime ∧ (24 * (880 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 : ∃ a ≤ 881, (24 * a + 17).Prime ∧ (24 * (881 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 : ∃ a ≤ 882, (24 * a + 17).Prime ∧ (24 * (882 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 : ∃ a ≤ 883, (24 * a + 17).Prime ∧ (24 * (883 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 : ∃ a ≤ 884, (24 * a + 17).Prime ∧ (24 * (884 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 : ∃ a ≤ 885, (24 * a + 17).Prime ∧ (24 * (885 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 : ∃ a ≤ 886, (24 * a + 17).Prime ∧ (24 * (886 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 : ∃ a ≤ 887, (24 * a + 17).Prime ∧ (24 * (887 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 : ∃ a ≤ 888, (24 * a + 17).Prime ∧ (24 * (888 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 : ∃ a ≤ 889, (24 * a + 17).Prime ∧ (24 * (889 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 : ∃ a ≤ 890, (24 * a + 17).Prime ∧ (24 * (890 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 : ∃ a ≤ 891, (24 * a + 17).Prime ∧ (24 * (891 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 : ∃ a ≤ 892, (24 * a + 17).Prime ∧ (24 * (892 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 : ∃ a ≤ 893, (24 * a + 17).Prime ∧ (24 * (893 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 : ∃ a ≤ 894, (24 * a + 17).Prime ∧ (24 * (894 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 : ∃ a ≤ 895, (24 * a + 17).Prime ∧ (24 * (895 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 : ∃ a ≤ 896, (24 * a + 17).Prime ∧ (24 * (896 - a) + 5).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 : ∃ a ≤ 897, (24 * a + 17).Prime ∧ (24 * (897 - a) + 5).Prime :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 : ∃ a ≤ 898, (24 * a + 17).Prime ∧ (24 * (898 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 : ∃ a ≤ 899, (24 * a + 17).Prime ∧ (24 * (899 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 : ∃ a ≤ 900, (24 * a + 17).Prime ∧ (24 * (900 - a) + 5).Prime :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_901 : ∃ a ≤ 901, (24 * a + 17).Prime ∧ (24 * (901 - a) + 5).Prime :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 : ∃ a ≤ 902, (24 * a + 17).Prime ∧ (24 * (902 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ a ≤ 903, (24 * a + 17).Prime ∧ (24 * (903 - a) + 5).Prime :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ a ≤ 904, (24 * a + 17).Prime ∧ (24 * (904 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ a ≤ 905, (24 * a + 17).Prime ∧ (24 * (905 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ a ≤ 906, (24 * a + 17).Prime ∧ (24 * (906 - a) + 5).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ a ≤ 907, (24 * a + 17).Prime ∧ (24 * (907 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ a ≤ 908, (24 * a + 17).Prime ∧ (24 * (908 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ a ≤ 909, (24 * a + 17).Prime ∧ (24 * (909 - a) + 5).Prime :=
  ⟨0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ a ≤ 910, (24 * a + 17).Prime ∧ (24 * (910 - a) + 5).Prime :=
  ⟨1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ a ≤ 911, (24 * a + 17).Prime ∧ (24 * (911 - a) + 5).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩

private theorem block_762_786 (k : ℕ) (hlo : 762 ≤ k) (hhi : k ≤ 786) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_787_811 (k : ℕ) (hlo : 787 ≤ k) (hhi : k ≤ 811) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_812_836 (k : ℕ) (hlo : 812 ≤ k) (hhi : k ≤ 836) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_837_861 (k : ℕ) (hlo : 837 ≤ k) (hhi : k ≤ 861) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_862_886 (k : ℕ) (hlo : 862 ≤ k) (hhi : k ≤ 886) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
private theorem block_887_911 (k : ℕ) (hlo : 887 ≤ k) (hhi : k ≤ 911) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  interval_cases k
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
  · exact exists_902
  · exact exists_903
  · exact exists_904
  · exact exists_905
  · exact exists_906
  · exact exists_907
  · exact exists_908
  · exact exists_909
  · exact exists_910
  · exact exists_911

private theorem of_range (k : ℕ) (hlo : 762 ≤ k) (hN : k ≤ 911) :
    ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime := by
  rcases Nat.lt_or_ge k 787 with h787 | h787
  · exact block_762_786 k hlo (Nat.lt_succ_iff.mp h787)
  rcases Nat.lt_or_ge k 812 with h812 | h812
  · exact block_787_811 k h787 (Nat.lt_succ_iff.mp h812)
  rcases Nat.lt_or_ge k 837 with h837 | h837
  · exact block_812_836 k h812 (Nat.lt_succ_iff.mp h837)
  rcases Nat.lt_or_ge k 862 with h862 | h862
  · exact block_837_861 k h837 (Nat.lt_succ_iff.mp h862)
  rcases Nat.lt_or_ge k 887 with h887 | h887
  · exact block_862_886 k h862 (Nat.lt_succ_iff.mp h887)
  exact block_887_911 k h887 hN

def H1 : Prop := ∀ k : ℕ, 761 < k → k ≤ 911 → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

def H2 : Prop := ∀ k : ℕ, 911 < k → ∃ a ≤ k, (24 * a + 17).Prime ∧ (24 * (k - a) + 5).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 762 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 911
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a071636_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

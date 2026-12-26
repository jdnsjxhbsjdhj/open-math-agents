import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (hnp : ¬ (6 * 801 + 7).Prime) :
    ∃ a b : ℕ, a + b = 801 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_802 (hnp : ¬ (6 * 802 + 7).Prime) :
    ∃ a b : ℕ, a + b = 802 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (hnp : ¬ (6 * 803 + 7).Prime) :
    ∃ a b : ℕ, a + b = 803 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_804 (hnp : ¬ (6 * 804 + 7).Prime) :
    ∃ a b : ℕ, a + b = 804 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_805 (hnp : ¬ (6 * 805 + 7).Prime) :
    ∃ a b : ℕ, a + b = 805 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 799, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_806 (hnp : ¬ (6 * 806 + 7).Prime) :
    ∃ a b : ℕ, a + b = 806 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_807 (hnp : ¬ (6 * 807 + 7).Prime) :
    ∃ a b : ℕ, a + b = 807 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 798, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_808 (hnp : ¬ (6 * 808 + 7).Prime) :
    ∃ a b : ℕ, a + b = 808 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (hnp : ¬ (6 * 809 + 7).Prime) :
    ∃ a b : ℕ, a + b = 809 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_810 (hnp : ¬ (6 * 810 + 7).Prime) :
    ∃ a b : ℕ, a + b = 810 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 799, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_811 (hnp : ¬ (6 * 811 + 7).Prime) :
    ∃ a b : ℕ, a + b = 811 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_812 (hnp : ¬ (6 * 812 + 7).Prime) :
    ∃ a b : ℕ, a + b = 812 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 812, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (hnp : ¬ (6 * 813 + 7).Prime) :
    ∃ a b : ℕ, a + b = 813 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 812, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_814 (hnp : ¬ (6 * 814 + 7).Prime) :
    ∃ a b : ℕ, a + b = 814 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 814, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (hnp : ¬ (6 * 815 + 7).Prime) :
    ∃ a b : ℕ, a + b = 815 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 814, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_816 (hnp : ¬ (6 * 816 + 7).Prime) :
    ∃ a b : ℕ, a + b = 816 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_817 (hnp : ¬ (6 * 817 + 7).Prime) :
    ∃ a b : ℕ, a + b = 817 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_818 (hnp : ¬ (6 * 818 + 7).Prime) :
    ∃ a b : ℕ, a + b = 818 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 814, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_819 (hnp : ¬ (6 * 819 + 7).Prime) :
    ∃ a b : ℕ, a + b = 819 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_820 (hnp : ¬ (6 * 820 + 7).Prime) :
    ∃ a b : ℕ, a + b = 820 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 819, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (hnp : ¬ (6 * 821 + 7).Prime) :
    ∃ a b : ℕ, a + b = 821 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_822 (hnp : ¬ (6 * 822 + 7).Prime) :
    ∃ a b : ℕ, a + b = 822 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (hnp : ¬ (6 * 823 + 7).Prime) :
    ∃ a b : ℕ, a + b = 823 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_824 (hnp : ¬ (6 * 824 + 7).Prime) :
    ∃ a b : ℕ, a + b = 824 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_825 (hnp : ¬ (6 * 825 + 7).Prime) :
    ∃ a b : ℕ, a + b = 825 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_826 (hnp : ¬ (6 * 826 + 7).Prime) :
    ∃ a b : ℕ, a + b = 826 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 822, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (hnp : ¬ (6 * 827 + 7).Prime) :
    ∃ a b : ℕ, a + b = 827 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_828 (hnp : ¬ (6 * 828 + 7).Prime) :
    ∃ a b : ℕ, a + b = 828 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_829 (hnp : ¬ (6 * 829 + 7).Prime) :
    ∃ a b : ℕ, a + b = 829 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 828, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_830 (hnp : ¬ (6 * 830 + 7).Prime) :
    ∃ a b : ℕ, a + b = 830 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_831 (hnp : ¬ (6 * 831 + 7).Prime) :
    ∃ a b : ℕ, a + b = 831 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_832 (hnp : ¬ (6 * 832 + 7).Prime) :
    ∃ a b : ℕ, a + b = 832 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_833 (hnp : ¬ (6 * 833 + 7).Prime) :
    ∃ a b : ℕ, a + b = 833 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_834 (hnp : ¬ (6 * 834 + 7).Prime) :
    ∃ a b : ℕ, a + b = 834 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_835 (hnp : ¬ (6 * 835 + 7).Prime) :
    ∃ a b : ℕ, a + b = 835 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 834, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_836 (hnp : ¬ (6 * 836 + 7).Prime) :
    ∃ a b : ℕ, a + b = 836 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_837 (hnp : ¬ (6 * 837 + 7).Prime) :
    ∃ a b : ℕ, a + b = 837 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 836, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_838 (hnp : ¬ (6 * 838 + 7).Prime) :
    ∃ a b : ℕ, a + b = 838 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 836, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (hnp : ¬ (6 * 839 + 7).Prime) :
    ∃ a b : ℕ, a + b = 839 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_840 (hnp : ¬ (6 * 840 + 7).Prime) :
    ∃ a b : ℕ, a + b = 840 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (hnp : ¬ (6 * 841 + 7).Prime) :
    ∃ a b : ℕ, a + b = 841 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 841, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_842 (hnp : ¬ (6 * 842 + 7).Prime) :
    ∃ a b : ℕ, a + b = 842 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_843 (hnp : ¬ (6 * 843 + 7).Prime) :
    ∃ a b : ℕ, a + b = 843 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 841, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_844 (hnp : ¬ (6 * 844 + 7).Prime) :
    ∃ a b : ℕ, a + b = 844 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (hnp : ¬ (6 * 845 + 7).Prime) :
    ∃ a b : ℕ, a + b = 845 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_846 (hnp : ¬ (6 * 846 + 7).Prime) :
    ∃ a b : ℕ, a + b = 846 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 846, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_847 (hnp : ¬ (6 * 847 + 7).Prime) :
    ∃ a b : ℕ, a + b = 847 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_848 (hnp : ¬ (6 * 848 + 7).Prime) :
    ∃ a b : ℕ, a + b = 848 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_849 (hnp : ¬ (6 * 849 + 7).Prime) :
    ∃ a b : ℕ, a + b = 849 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_850 (hnp : ¬ (6 * 850 + 7).Prime) :
    ∃ a b : ℕ, a + b = 850 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_851 (hnp : ¬ (6 * 851 + 7).Prime) :
    ∃ a b : ℕ, a + b = 851 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_852 (hnp : ¬ (6 * 852 + 7).Prime) :
    ∃ a b : ℕ, a + b = 852 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_853 (hnp : ¬ (6 * 853 + 7).Prime) :
    ∃ a b : ℕ, a + b = 853 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_854 (hnp : ¬ (6 * 854 + 7).Prime) :
    ∃ a b : ℕ, a + b = 854 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨31, 823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_855 (hnp : ¬ (6 * 855 + 7).Prime) :
    ∃ a b : ℕ, a + b = 855 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 849, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_856 (hnp : ¬ (6 * 856 + 7).Prime) :
    ∃ a b : ℕ, a + b = 856 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (hnp : ¬ (6 * 857 + 7).Prime) :
    ∃ a b : ℕ, a + b = 857 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 857, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_858 (hnp : ¬ (6 * 858 + 7).Prime) :
    ∃ a b : ℕ, a + b = 858 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (hnp : ¬ (6 * 859 + 7).Prime) :
    ∃ a b : ℕ, a + b = 859 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_860 (hnp : ¬ (6 * 860 + 7).Prime) :
    ∃ a b : ℕ, a + b = 860 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_861 (hnp : ¬ (6 * 861 + 7).Prime) :
    ∃ a b : ℕ, a + b = 861 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_862 (hnp : ¬ (6 * 862 + 7).Prime) :
    ∃ a b : ℕ, a + b = 862 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_863 (hnp : ¬ (6 * 863 + 7).Prime) :
    ∃ a b : ℕ, a + b = 863 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_864 (hnp : ¬ (6 * 864 + 7).Prime) :
    ∃ a b : ℕ, a + b = 864 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (hnp : ¬ (6 * 865 + 7).Prime) :
    ∃ a b : ℕ, a + b = 865 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_866 (hnp : ¬ (6 * 866 + 7).Prime) :
    ∃ a b : ℕ, a + b = 866 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_867 (hnp : ¬ (6 * 867 + 7).Prime) :
    ∃ a b : ℕ, a + b = 867 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_868 (hnp : ¬ (6 * 868 + 7).Prime) :
    ∃ a b : ℕ, a + b = 868 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (hnp : ¬ (6 * 869 + 7).Prime) :
    ∃ a b : ℕ, a + b = 869 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 858, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_870 (hnp : ¬ (6 * 870 + 7).Prime) :
    ∃ a b : ℕ, a + b = 870 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_871 (hnp : ¬ (6 * 871 + 7).Prime) :
    ∃ a b : ℕ, a + b = 871 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_872 (hnp : ¬ (6 * 872 + 7).Prime) :
    ∃ a b : ℕ, a + b = 872 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (hnp : ¬ (6 * 873 + 7).Prime) :
    ∃ a b : ℕ, a + b = 873 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_874 (hnp : ¬ (6 * 874 + 7).Prime) :
    ∃ a b : ℕ, a + b = 874 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 872, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (hnp : ¬ (6 * 875 + 7).Prime) :
    ∃ a b : ℕ, a + b = 875 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_876 (hnp : ¬ (6 * 876 + 7).Prime) :
    ∃ a b : ℕ, a + b = 876 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_877 (hnp : ¬ (6 * 877 + 7).Prime) :
    ∃ a b : ℕ, a + b = 877 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 876, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_878 (hnp : ¬ (6 * 878 + 7).Prime) :
    ∃ a b : ℕ, a + b = 878 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 878, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (hnp : ¬ (6 * 879 + 7).Prime) :
    ∃ a b : ℕ, a + b = 879 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_880 (hnp : ¬ (6 * 880 + 7).Prime) :
    ∃ a b : ℕ, a + b = 880 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (hnp : ¬ (6 * 881 + 7).Prime) :
    ∃ a b : ℕ, a + b = 881 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_882 (hnp : ¬ (6 * 882 + 7).Prime) :
    ∃ a b : ℕ, a + b = 882 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (hnp : ¬ (6 * 883 + 7).Prime) :
    ∃ a b : ℕ, a + b = 883 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_884 (hnp : ¬ (6 * 884 + 7).Prime) :
    ∃ a b : ℕ, a + b = 884 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (hnp : ¬ (6 * 885 + 7).Prime) :
    ∃ a b : ℕ, a + b = 885 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_886 (hnp : ¬ (6 * 886 + 7).Prime) :
    ∃ a b : ℕ, a + b = 886 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_887 (hnp : ¬ (6 * 887 + 7).Prime) :
    ∃ a b : ℕ, a + b = 887 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_888 (hnp : ¬ (6 * 888 + 7).Prime) :
    ∃ a b : ℕ, a + b = 888 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_889 (hnp : ¬ (6 * 889 + 7).Prime) :
    ∃ a b : ℕ, a + b = 889 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_890 (hnp : ¬ (6 * 890 + 7).Prime) :
    ∃ a b : ℕ, a + b = 890 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_891 (hnp : ¬ (6 * 891 + 7).Prime) :
    ∃ a b : ℕ, a + b = 891 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_892 (hnp : ¬ (6 * 892 + 7).Prime) :
    ∃ a b : ℕ, a + b = 892 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (hnp : ¬ (6 * 893 + 7).Prime) :
    ∃ a b : ℕ, a + b = 893 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_894 (hnp : ¬ (6 * 894 + 7).Prime) :
    ∃ a b : ℕ, a + b = 894 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_895 (hnp : ¬ (6 * 895 + 7).Prime) :
    ∃ a b : ℕ, a + b = 895 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 891, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_896 (hnp : ¬ (6 * 896 + 7).Prime) :
    ∃ a b : ℕ, a + b = 896 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 896, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (hnp : ¬ (6 * 897 + 7).Prime) :
    ∃ a b : ℕ, a + b = 897 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 897, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_898 (hnp : ¬ (6 * 898 + 7).Prime) :
    ∃ a b : ℕ, a + b = 898 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 898, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (hnp : ¬ (6 * 899 + 7).Prime) :
    ∃ a b : ℕ, a + b = 899 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 899, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_900 (hnp : ¬ (6 * 900 + 7).Prime) :
    ∃ a b : ℕ, a + b = 900 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_901 (hnp : ¬ (6 * 901 + 7).Prime) :
    ∃ a b : ℕ, a + b = 901 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_902 (hnp : ¬ (6 * 902 + 7).Prime) :
    ∃ a b : ℕ, a + b = 902 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_903 (hnp : ¬ (6 * 903 + 7).Prime) :
    ∃ a b : ℕ, a + b = 903 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 902, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 (hnp : ¬ (6 * 904 + 7).Prime) :
    ∃ a b : ℕ, a + b = 904 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_905 (hnp : ¬ (6 * 905 + 7).Prime) :
    ∃ a b : ℕ, a + b = 905 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_906 (hnp : ¬ (6 * 906 + 7).Prime) :
    ∃ a b : ℕ, a + b = 906 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_907 (hnp : ¬ (6 * 907 + 7).Prime) :
    ∃ a b : ℕ, a + b = 907 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_908 (hnp : ¬ (6 * 908 + 7).Prime) :
    ∃ a b : ℕ, a + b = 908 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 906, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (hnp : ¬ (6 * 909 + 7).Prime) :
    ∃ a b : ℕ, a + b = 909 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 898, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hnp : ¬ (6 * 910 + 7).Prime) :
    ∃ a b : ℕ, a + b = 910 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 906, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (hnp : ¬ (6 * 911 + 7).Prime) :
    ∃ a b : ℕ, a + b = 911 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 (hnp : ¬ (6 * 912 + 7).Prime) :
    ∃ a b : ℕ, a + b = 912 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_913 (hnp : ¬ (6 * 913 + 7).Prime) :
    ∃ a b : ℕ, a + b = 913 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hnp : ¬ (6 * 914 + 7).Prime) :
    ∃ a b : ℕ, a + b = 914 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (hnp : ¬ (6 * 915 + 7).Prime) :
    ∃ a b : ℕ, a + b = 915 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 (hnp : ¬ (6 * 916 + 7).Prime) :
    ∃ a b : ℕ, a + b = 916 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_917 (hnp : ¬ (6 * 917 + 7).Prime) :
    ∃ a b : ℕ, a + b = 917 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hnp : ¬ (6 * 918 + 7).Prime) :
    ∃ a b : ℕ, a + b = 918 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 917, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (hnp : ¬ (6 * 919 + 7).Prime) :
    ∃ a b : ℕ, a + b = 919 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_920 (hnp : ¬ (6 * 920 + 7).Prime) :
    ∃ a b : ℕ, a + b = 920 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_921 (hnp : ¬ (6 * 921 + 7).Prime) :
    ∃ a b : ℕ, a + b = 921 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hnp : ¬ (6 * 922 + 7).Prime) :
    ∃ a b : ℕ, a + b = 922 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hnp : ¬ (6 * 923 + 7).Prime) :
    ∃ a b : ℕ, a + b = 923 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hnp : ¬ (6 * 924 + 7).Prime) :
    ∃ a b : ℕ, a + b = 924 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 913, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hnp : ¬ (6 * 925 + 7).Prime) :
    ∃ a b : ℕ, a + b = 925 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_926 (hnp : ¬ (6 * 926 + 7).Prime) :
    ∃ a b : ℕ, a + b = 926 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_927 (hnp : ¬ (6 * 927 + 7).Prime) :
    ∃ a b : ℕ, a + b = 927 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_928 (hnp : ¬ (6 * 928 + 7).Prime) :
    ∃ a b : ℕ, a + b = 928 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 928, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hnp : ¬ (6 * 929 + 7).Prime) :
    ∃ a b : ℕ, a + b = 929 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_930 (hnp : ¬ (6 * 930 + 7).Prime) :
    ∃ a b : ℕ, a + b = 930 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 928, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hnp : ¬ (6 * 931 + 7).Prime) :
    ∃ a b : ℕ, a + b = 931 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hnp : ¬ (6 * 932 + 7).Prime) :
    ∃ a b : ℕ, a + b = 932 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hnp : ¬ (6 * 933 + 7).Prime) :
    ∃ a b : ℕ, a + b = 933 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hnp : ¬ (6 * 934 + 7).Prime) :
    ∃ a b : ℕ, a + b = 934 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 928, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hnp : ¬ (6 * 935 + 7).Prime) :
    ∃ a b : ℕ, a + b = 935 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hnp : ¬ (6 * 936 + 7).Prime) :
    ∃ a b : ℕ, a + b = 936 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_937 (hnp : ¬ (6 * 937 + 7).Prime) :
    ∃ a b : ℕ, a + b = 937 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 931, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hnp : ¬ (6 * 938 + 7).Prime) :
    ∃ a b : ℕ, a + b = 938 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hnp : ¬ (6 * 939 + 7).Prime) :
    ∃ a b : ℕ, a + b = 939 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_940 (hnp : ¬ (6 * 940 + 7).Prime) :
    ∃ a b : ℕ, a + b = 940 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_941 (hnp : ¬ (6 * 941 + 7).Prime) :
    ∃ a b : ℕ, a + b = 941 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_942 (hnp : ¬ (6 * 942 + 7).Prime) :
    ∃ a b : ℕ, a + b = 942 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_943 (hnp : ¬ (6 * 943 + 7).Prime) :
    ∃ a b : ℕ, a + b = 943 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 942, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hnp : ¬ (6 * 944 + 7).Prime) :
    ∃ a b : ℕ, a + b = 944 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hnp : ¬ (6 * 945 + 7).Prime) :
    ∃ a b : ℕ, a + b = 945 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hnp : ¬ (6 * 946 + 7).Prime) :
    ∃ a b : ℕ, a + b = 946 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_947 (hnp : ¬ (6 * 947 + 7).Prime) :
    ∃ a b : ℕ, a + b = 947 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_948 (hnp : ¬ (6 * 948 + 7).Prime) :
    ∃ a b : ℕ, a + b = 948 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hnp : ¬ (6 * 949 + 7).Prime) :
    ∃ a b : ℕ, a + b = 949 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_950 (hnp : ¬ (6 * 950 + 7).Prime) :
    ∃ a b : ℕ, a + b = 950 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
  · exact exists_856 h0
  · exact exists_857 h0
  · exact exists_858 h0
  · exact exists_859 h0
  · exact exists_860 h0
  · exact exists_861 h0
  · exact exists_862 h0
  · exact exists_863 h0
  · exact exists_864 h0
  · exact exists_865 h0
  · exact exists_866 h0
  · exact exists_867 h0
  · exact exists_868 h0
  · exact exists_869 h0
  · exact exists_870 h0
  · exact exists_871 h0
  · exact exists_872 h0
  · exact exists_873 h0
  · exact exists_874 h0
  · exact exists_875 h0
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
  · exact exists_881 h0
  · exact exists_882 h0
  · exact exists_883 h0
  · exact exists_884 h0
  · exact exists_885 h0
  · exact exists_886 h0
  · exact exists_887 h0
  · exact exists_888 h0
  · exact exists_889 h0
  · exact exists_890 h0
  · exact exists_891 h0
  · exact exists_892 h0
  · exact exists_893 h0
  · exact exists_894 h0
  · exact exists_895 h0
  · exact exists_896 h0
  · exact exists_897 h0
  · exact exists_898 h0
  · exact exists_899 h0
  · exact exists_900 h0
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
  · exact exists_906 h0
  · exact exists_907 h0
  · exact exists_908 h0
  · exact exists_909 h0
  · exact exists_910 h0
  · exact exists_911 h0
  · exact exists_912 h0
  · exact exists_913 h0
  · exact exists_914 h0
  · exact exists_915 h0
  · exact exists_916 h0
  · exact exists_917 h0
  · exact exists_918 h0
  · exact exists_919 h0
  · exact exists_920 h0
  · exact exists_921 h0
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  interval_cases n
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
  · exact exists_931 h0
  · exact exists_932 h0
  · exact exists_933 h0
  · exact exists_934 h0
  · exact exists_935 h0
  · exact exists_936 h0
  · exact exists_937 h0
  · exact exists_938 h0
  · exact exists_939 h0
  · exact exists_940 h0
  · exact exists_941 h0
  · exact exists_942 h0
  · exact exists_943 h0
  · exact exists_944 h0
  · exact exists_945 h0
  · exact exists_946 h0
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  exact block_926_950 n h926 hN h0

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 950 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

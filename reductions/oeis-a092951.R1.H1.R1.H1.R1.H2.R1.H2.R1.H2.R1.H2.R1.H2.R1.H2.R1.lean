import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092951.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 950 (cases in [801, 950]). -/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_801 (he : 801 % 2 = 0) (hc : ¬ Nat.Prime (2 * 801 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 801 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 801 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_802 (he : 802 % 2 = 0) (hc : ¬ Nat.Prime (2 * 802 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 802 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 802 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_803 (he : 803 % 2 = 0) (hc : ¬ Nat.Prime (2 * 803 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 803 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 803 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_804 (he : 804 % 2 = 0) (hc : ¬ Nat.Prime (2 * 804 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 804 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 804 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_805 (he : 805 % 2 = 0) (hc : ¬ Nat.Prime (2 * 805 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 805 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 805 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_806 (he : 806 % 2 = 0) (hc : ¬ Nat.Prime (2 * 806 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 806 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 806 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_807 (he : 807 % 2 = 0) (hc : ¬ Nat.Prime (2 * 807 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 807 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 807 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_808 (he : 808 % 2 = 0) (hc : ¬ Nat.Prime (2 * 808 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 808 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 808 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_809 (he : 809 % 2 = 0) (hc : ¬ Nat.Prime (2 * 809 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 809 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 809 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_810 (he : 810 % 2 = 0) (hc : ¬ Nat.Prime (2 * 810 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 810 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 810 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_811 (he : 811 % 2 = 0) (hc : ¬ Nat.Prime (2 * 811 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 811 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 811 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_812 (he : 812 % 2 = 0) (hc : ¬ Nat.Prime (2 * 812 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 812 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 812 + k ^ 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_813 (he : 813 % 2 = 0) (hc : ¬ Nat.Prime (2 * 813 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 813 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 813 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_814 (he : 814 % 2 = 0) (hc : ¬ Nat.Prime (2 * 814 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 814 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 814 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_815 (he : 815 % 2 = 0) (hc : ¬ Nat.Prime (2 * 815 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 815 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 815 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_816 (he : 816 % 2 = 0) (hc : ¬ Nat.Prime (2 * 816 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 816 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 816 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_817 (he : 817 % 2 = 0) (hc : ¬ Nat.Prime (2 * 817 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 817 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 817 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_818 (he : 818 % 2 = 0) (hc : ¬ Nat.Prime (2 * 818 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 818 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 818 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_819 (he : 819 % 2 = 0) (hc : ¬ Nat.Prime (2 * 819 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 819 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 819 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_820 (he : 820 % 2 = 0) (hc : ¬ Nat.Prime (2 * 820 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 820 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 820 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_821 (he : 821 % 2 = 0) (hc : ¬ Nat.Prime (2 * 821 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 821 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 821 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_822 (he : 822 % 2 = 0) (hc : ¬ Nat.Prime (2 * 822 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 822 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 822 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_823 (he : 823 % 2 = 0) (hc : ¬ Nat.Prime (2 * 823 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 823 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 823 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_824 (he : 824 % 2 = 0) (hc : ¬ Nat.Prime (2 * 824 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 824 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 824 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_825 (he : 825 % 2 = 0) (hc : ¬ Nat.Prime (2 * 825 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 825 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 825 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_826 (he : 826 % 2 = 0) (hc : ¬ Nat.Prime (2 * 826 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 826 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 826 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_827 (he : 827 % 2 = 0) (hc : ¬ Nat.Prime (2 * 827 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 827 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 827 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_828 (he : 828 % 2 = 0) (hc : ¬ Nat.Prime (2 * 828 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 828 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 828 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_829 (he : 829 % 2 = 0) (hc : ¬ Nat.Prime (2 * 829 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 829 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 829 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_830 (he : 830 % 2 = 0) (hc : ¬ Nat.Prime (2 * 830 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 830 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 830 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_831 (he : 831 % 2 = 0) (hc : ¬ Nat.Prime (2 * 831 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 831 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 831 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_832 (he : 832 % 2 = 0) (hc : ¬ Nat.Prime (2 * 832 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 832 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 832 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_833 (he : 833 % 2 = 0) (hc : ¬ Nat.Prime (2 * 833 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 833 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 833 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_834 (he : 834 % 2 = 0) (hc : ¬ Nat.Prime (2 * 834 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 834 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 834 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_835 (he : 835 % 2 = 0) (hc : ¬ Nat.Prime (2 * 835 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 835 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 835 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_836 (he : 836 % 2 = 0) (hc : ¬ Nat.Prime (2 * 836 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 836 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 836 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_837 (he : 837 % 2 = 0) (hc : ¬ Nat.Prime (2 * 837 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 837 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 837 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_838 (he : 838 % 2 = 0) (hc : ¬ Nat.Prime (2 * 838 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 838 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 838 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_839 (he : 839 % 2 = 0) (hc : ¬ Nat.Prime (2 * 839 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 839 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 839 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_840 (he : 840 % 2 = 0) (hc : ¬ Nat.Prime (2 * 840 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 840 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 840 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_841 (he : 841 % 2 = 0) (hc : ¬ Nat.Prime (2 * 841 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 841 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 841 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_842 (he : 842 % 2 = 0) (hc : ¬ Nat.Prime (2 * 842 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 842 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 842 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_843 (he : 843 % 2 = 0) (hc : ¬ Nat.Prime (2 * 843 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 843 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 843 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_844 (he : 844 % 2 = 0) (hc : ¬ Nat.Prime (2 * 844 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 844 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 844 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_845 (he : 845 % 2 = 0) (hc : ¬ Nat.Prime (2 * 845 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 845 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 845 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_846 (he : 846 % 2 = 0) (hc : ¬ Nat.Prime (2 * 846 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 846 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 846 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_847 (he : 847 % 2 = 0) (hc : ¬ Nat.Prime (2 * 847 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 847 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 847 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_848 (he : 848 % 2 = 0) (hc : ¬ Nat.Prime (2 * 848 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 848 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 848 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_849 (he : 849 % 2 = 0) (hc : ¬ Nat.Prime (2 * 849 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 849 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 849 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_850 (he : 850 % 2 = 0) (hc : ¬ Nat.Prime (2 * 850 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 850 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 850 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_851 (he : 851 % 2 = 0) (hc : ¬ Nat.Prime (2 * 851 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 851 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 851 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_852 (he : 852 % 2 = 0) (hc : ¬ Nat.Prime (2 * 852 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 852 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 852 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_853 (he : 853 % 2 = 0) (hc : ¬ Nat.Prime (2 * 853 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 853 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 853 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_854 (he : 854 % 2 = 0) (hc : ¬ Nat.Prime (2 * 854 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 854 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 854 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_855 (he : 855 % 2 = 0) (hc : ¬ Nat.Prime (2 * 855 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 855 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 855 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_856 (he : 856 % 2 = 0) (hc : ¬ Nat.Prime (2 * 856 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 856 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 856 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_857 (he : 857 % 2 = 0) (hc : ¬ Nat.Prime (2 * 857 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 857 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 857 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_858 (he : 858 % 2 = 0) (hc : ¬ Nat.Prime (2 * 858 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 858 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 858 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_859 (he : 859 % 2 = 0) (hc : ¬ Nat.Prime (2 * 859 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 859 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 859 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_860 (he : 860 % 2 = 0) (hc : ¬ Nat.Prime (2 * 860 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 860 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 860 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_861 (he : 861 % 2 = 0) (hc : ¬ Nat.Prime (2 * 861 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 861 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 861 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_862 (he : 862 % 2 = 0) (hc : ¬ Nat.Prime (2 * 862 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 862 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 862 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_863 (he : 863 % 2 = 0) (hc : ¬ Nat.Prime (2 * 863 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 863 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 863 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_864 (he : 864 % 2 = 0) (hc : ¬ Nat.Prime (2 * 864 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 864 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 864 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_865 (he : 865 % 2 = 0) (hc : ¬ Nat.Prime (2 * 865 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 865 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 865 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_866 (he : 866 % 2 = 0) (hc : ¬ Nat.Prime (2 * 866 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 866 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 866 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_867 (he : 867 % 2 = 0) (hc : ¬ Nat.Prime (2 * 867 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 867 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 867 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_868 (he : 868 % 2 = 0) (hc : ¬ Nat.Prime (2 * 868 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 868 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 868 + k ^ 2) :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_869 (he : 869 % 2 = 0) (hc : ¬ Nat.Prime (2 * 869 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 869 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 869 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_870 (he : 870 % 2 = 0) (hc : ¬ Nat.Prime (2 * 870 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 870 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 870 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_871 (he : 871 % 2 = 0) (hc : ¬ Nat.Prime (2 * 871 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 871 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 871 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_872 (he : 872 % 2 = 0) (hc : ¬ Nat.Prime (2 * 872 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 872 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 872 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_873 (he : 873 % 2 = 0) (hc : ¬ Nat.Prime (2 * 873 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 873 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 873 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_874 (he : 874 % 2 = 0) (hc : ¬ Nat.Prime (2 * 874 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 874 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 874 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_875 (he : 875 % 2 = 0) (hc : ¬ Nat.Prime (2 * 875 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 875 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 875 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_876 (he : 876 % 2 = 0) (hc : ¬ Nat.Prime (2 * 876 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 876 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 876 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_877 (he : 877 % 2 = 0) (hc : ¬ Nat.Prime (2 * 877 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 877 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 877 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_878 (he : 878 % 2 = 0) (hc : ¬ Nat.Prime (2 * 878 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 878 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 878 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_879 (he : 879 % 2 = 0) (hc : ¬ Nat.Prime (2 * 879 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 879 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 879 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_880 (he : 880 % 2 = 0) (hc : ¬ Nat.Prime (2 * 880 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 880 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 880 + k ^ 2) :=
  ⟨57, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_881 (he : 881 % 2 = 0) (hc : ¬ Nat.Prime (2 * 881 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 881 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 881 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_882 (he : 882 % 2 = 0) (hc : ¬ Nat.Prime (2 * 882 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 882 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 882 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_883 (he : 883 % 2 = 0) (hc : ¬ Nat.Prime (2 * 883 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 883 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 883 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_884 (he : 884 % 2 = 0) (hc : ¬ Nat.Prime (2 * 884 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 884 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 884 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_885 (he : 885 % 2 = 0) (hc : ¬ Nat.Prime (2 * 885 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 885 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 885 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_886 (he : 886 % 2 = 0) (hc : ¬ Nat.Prime (2 * 886 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 886 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 886 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_887 (he : 887 % 2 = 0) (hc : ¬ Nat.Prime (2 * 887 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 887 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 887 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_888 (he : 888 % 2 = 0) (hc : ¬ Nat.Prime (2 * 888 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 888 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 888 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_889 (he : 889 % 2 = 0) (hc : ¬ Nat.Prime (2 * 889 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 889 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 889 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_890 (he : 890 % 2 = 0) (hc : ¬ Nat.Prime (2 * 890 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 890 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 890 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_891 (he : 891 % 2 = 0) (hc : ¬ Nat.Prime (2 * 891 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 891 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 891 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_892 (he : 892 % 2 = 0) (hc : ¬ Nat.Prime (2 * 892 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 892 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 892 + k ^ 2) :=
  ⟨93, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_893 (he : 893 % 2 = 0) (hc : ¬ Nat.Prime (2 * 893 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 893 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 893 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_894 (he : 894 % 2 = 0) (hc : ¬ Nat.Prime (2 * 894 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 894 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 894 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_895 (he : 895 % 2 = 0) (hc : ¬ Nat.Prime (2 * 895 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 895 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 895 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_896 (he : 896 % 2 = 0) (hc : ¬ Nat.Prime (2 * 896 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 896 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 896 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_897 (he : 897 % 2 = 0) (hc : ¬ Nat.Prime (2 * 897 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 897 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 897 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_898 (he : 898 % 2 = 0) (hc : ¬ Nat.Prime (2 * 898 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 898 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 898 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_899 (he : 899 % 2 = 0) (hc : ¬ Nat.Prime (2 * 899 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 899 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 899 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_900 (he : 900 % 2 = 0) (hc : ¬ Nat.Prime (2 * 900 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 900 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 900 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_901 (he : 901 % 2 = 0) (hc : ¬ Nat.Prime (2 * 901 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 901 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 901 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_902 (he : 902 % 2 = 0) (hc : ¬ Nat.Prime (2 * 902 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 902 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 902 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 (he : 903 % 2 = 0) (hc : ¬ Nat.Prime (2 * 903 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 903 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 903 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_904 (he : 904 % 2 = 0) (hc : ¬ Nat.Prime (2 * 904 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 904 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 904 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 (he : 905 % 2 = 0) (hc : ¬ Nat.Prime (2 * 905 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 905 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 905 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_906 (he : 906 % 2 = 0) (hc : ¬ Nat.Prime (2 * 906 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 906 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 906 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 (he : 907 % 2 = 0) (hc : ¬ Nat.Prime (2 * 907 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 907 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 907 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_908 (he : 908 % 2 = 0) (hc : ¬ Nat.Prime (2 * 908 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 908 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 908 + k ^ 2) :=
  ⟨25, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 (he : 909 % 2 = 0) (hc : ¬ Nat.Prime (2 * 909 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 909 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 909 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_910 (he : 910 % 2 = 0) (hc : ¬ Nat.Prime (2 * 910 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 910 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 910 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 (he : 911 % 2 = 0) (hc : ¬ Nat.Prime (2 * 911 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 911 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 911 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_912 (he : 912 % 2 = 0) (hc : ¬ Nat.Prime (2 * 912 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 912 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 912 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 (he : 913 % 2 = 0) (hc : ¬ Nat.Prime (2 * 913 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 913 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 913 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_914 (he : 914 % 2 = 0) (hc : ¬ Nat.Prime (2 * 914 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 914 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 914 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 (he : 915 % 2 = 0) (hc : ¬ Nat.Prime (2 * 915 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 915 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 915 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_916 (he : 916 % 2 = 0) (hc : ¬ Nat.Prime (2 * 916 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 916 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 916 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 (he : 917 % 2 = 0) (hc : ¬ Nat.Prime (2 * 917 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 917 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 917 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_918 (he : 918 % 2 = 0) (hc : ¬ Nat.Prime (2 * 918 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 918 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 918 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 (he : 919 % 2 = 0) (hc : ¬ Nat.Prime (2 * 919 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 919 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 919 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_920 (he : 920 % 2 = 0) (hc : ¬ Nat.Prime (2 * 920 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 920 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 920 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 (he : 921 % 2 = 0) (hc : ¬ Nat.Prime (2 * 921 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 921 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 921 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_922 (he : 922 % 2 = 0) (hc : ¬ Nat.Prime (2 * 922 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 922 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 922 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (he : 923 % 2 = 0) (hc : ¬ Nat.Prime (2 * 923 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 923 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 923 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_924 (he : 924 % 2 = 0) (hc : ¬ Nat.Prime (2 * 924 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 924 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 924 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (he : 925 % 2 = 0) (hc : ¬ Nat.Prime (2 * 925 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 925 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 925 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_926 (he : 926 % 2 = 0) (hc : ¬ Nat.Prime (2 * 926 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 926 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 926 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (he : 927 % 2 = 0) (hc : ¬ Nat.Prime (2 * 927 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 927 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 927 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_928 (he : 928 % 2 = 0) (hc : ¬ Nat.Prime (2 * 928 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 928 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 928 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (he : 929 % 2 = 0) (hc : ¬ Nat.Prime (2 * 929 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 929 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 929 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_930 (he : 930 % 2 = 0) (hc : ¬ Nat.Prime (2 * 930 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 930 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 930 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_931 (he : 931 % 2 = 0) (hc : ¬ Nat.Prime (2 * 931 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 931 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 931 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_932 (he : 932 % 2 = 0) (hc : ¬ Nat.Prime (2 * 932 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 932 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 932 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (he : 933 % 2 = 0) (hc : ¬ Nat.Prime (2 * 933 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 933 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 933 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_934 (he : 934 % 2 = 0) (hc : ¬ Nat.Prime (2 * 934 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 934 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 934 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (he : 935 % 2 = 0) (hc : ¬ Nat.Prime (2 * 935 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 935 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 935 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_936 (he : 936 % 2 = 0) (hc : ¬ Nat.Prime (2 * 936 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 936 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 936 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_937 (he : 937 % 2 = 0) (hc : ¬ Nat.Prime (2 * 937 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 937 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 937 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_938 (he : 938 % 2 = 0) (hc : ¬ Nat.Prime (2 * 938 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 938 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 938 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_939 (he : 939 % 2 = 0) (hc : ¬ Nat.Prime (2 * 939 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 939 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 939 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_940 (he : 940 % 2 = 0) (hc : ¬ Nat.Prime (2 * 940 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 940 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 940 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (he : 941 % 2 = 0) (hc : ¬ Nat.Prime (2 * 941 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 941 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 941 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_942 (he : 942 % 2 = 0) (hc : ¬ Nat.Prime (2 * 942 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 942 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 942 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (he : 943 % 2 = 0) (hc : ¬ Nat.Prime (2 * 943 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 943 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 943 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_944 (he : 944 % 2 = 0) (hc : ¬ Nat.Prime (2 * 944 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 944 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 944 + k ^ 2) :=
  absurd (by norm_num) hc
private theorem exists_945 (he : 945 % 2 = 0) (hc : ¬ Nat.Prime (2 * 945 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 945 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 945 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_946 (he : 946 % 2 = 0) (hc : ¬ Nat.Prime (2 * 946 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 946 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 946 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (he : 947 % 2 = 0) (hc : ¬ Nat.Prime (2 * 947 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 947 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 947 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_948 (he : 948 % 2 = 0) (hc : ¬ Nat.Prime (2 * 948 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 948 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 948 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (he : 949 % 2 = 0) (hc : ¬ Nat.Prime (2 * 949 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 949 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 949 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_950 (he : 950 % 2 = 0) (hc : ¬ Nat.Prime (2 * 950 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 950 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 950 + k ^ 2) :=
  absurd (by norm_num) hc

private theorem block_801_825 (n : ℕ) (hlo : 801 ≤ n) (hhi : n ≤ 825) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_826_850 (n : ℕ) (hlo : 826 ≤ n) (hhi : n ≤ 850) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
  · exact exists_871 h0 h1
  · exact exists_872 h0 h1
  · exact exists_873 h0 h1
  · exact exists_874 h0 h1
  · exact exists_875 h0 h1
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_876 h0 h1
  · exact exists_877 h0 h1
  · exact exists_878 h0 h1
  · exact exists_879 h0 h1
  · exact exists_880 h0 h1
  · exact exists_881 h0 h1
  · exact exists_882 h0 h1
  · exact exists_883 h0 h1
  · exact exists_884 h0 h1
  · exact exists_885 h0 h1
  · exact exists_886 h0 h1
  · exact exists_887 h0 h1
  · exact exists_888 h0 h1
  · exact exists_889 h0 h1
  · exact exists_890 h0 h1
  · exact exists_891 h0 h1
  · exact exists_892 h0 h1
  · exact exists_893 h0 h1
  · exact exists_894 h0 h1
  · exact exists_895 h0 h1
  · exact exists_896 h0 h1
  · exact exists_897 h0 h1
  · exact exists_898 h0 h1
  · exact exists_899 h0 h1
  · exact exists_900 h0 h1
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_901 h0 h1
  · exact exists_902 h0 h1
  · exact exists_903 h0 h1
  · exact exists_904 h0 h1
  · exact exists_905 h0 h1
  · exact exists_906 h0 h1
  · exact exists_907 h0 h1
  · exact exists_908 h0 h1
  · exact exists_909 h0 h1
  · exact exists_910 h0 h1
  · exact exists_911 h0 h1
  · exact exists_912 h0 h1
  · exact exists_913 h0 h1
  · exact exists_914 h0 h1
  · exact exists_915 h0 h1
  · exact exists_916 h0 h1
  · exact exists_917 h0 h1
  · exact exists_918 h0 h1
  · exact exists_919 h0 h1
  · exact exists_920 h0 h1
  · exact exists_921 h0 h1
  · exact exists_922 h0 h1
  · exact exists_923 h0 h1
  · exact exists_924 h0 h1
  · exact exists_925 h0 h1
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
  · exact exists_926 h0 h1
  · exact exists_927 h0 h1
  · exact exists_928 h0 h1
  · exact exists_929 h0 h1
  · exact exists_930 h0 h1
  · exact exists_931 h0 h1
  · exact exists_932 h0 h1
  · exact exists_933 h0 h1
  · exact exists_934 h0 h1
  · exact exists_935 h0 h1
  · exact exists_936 h0 h1
  · exact exists_937 h0 h1
  · exact exists_938 h0 h1
  · exact exists_939 h0 h1
  · exact exists_940 h0 h1
  · exact exists_941 h0 h1
  · exact exists_942 h0 h1
  · exact exists_943 h0 h1
  · exact exists_944 h0 h1
  · exact exists_945 h0 h1
  · exact exists_946 h0 h1
  · exact exists_947 h0 h1
  · exact exists_948 h0 h1
  · exact exists_949 h0 h1
  · exact exists_950 h0 h1

private theorem of_range (n : ℕ) (hlo : 801 ≤ n) (hN : n ≤ 950) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 826 with h826 | h826
  · exact block_801_825 n hlo (Nat.lt_succ_iff.mp h826) h0 h1
  rcases Nat.lt_or_ge n 851 with h851 | h851
  · exact block_826_850 n h826 (Nat.lt_succ_iff.mp h851) h0 h1
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n h851 (Nat.lt_succ_iff.mp h876) h0 h1
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0 h1
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0 h1
  exact block_926_950 n h926 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 950 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop := ∀ n : ℕ, 950 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 801 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 950
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

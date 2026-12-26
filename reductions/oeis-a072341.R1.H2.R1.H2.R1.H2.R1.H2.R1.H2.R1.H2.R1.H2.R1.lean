import OMAReductions.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072341.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 980 (cases in [831, 980]). -/

namespace OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a072341

private theorem exists_831 (_h1 : 1 ≤ 831) :
    ∃ k : ℕ, k ≤ 831 ∧ Nat.Prime (k * sigma 831 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 831 = 1112 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_832 (_h1 : 1 ≤ 832) :
    ∃ k : ℕ, k ≤ 832 ∧ Nat.Prime (k * sigma 832 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 832 = 1778 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_833 (_h1 : 1 ≤ 833) :
    ∃ k : ℕ, k ≤ 833 ∧ Nat.Prime (k * sigma 833 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 833 = 1026 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_834 (_h1 : 1 ≤ 834) :
    ∃ k : ℕ, k ≤ 834 ∧ Nat.Prime (k * sigma 834 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 834 = 1680 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_835 (_h1 : 1 ≤ 835) :
    ∃ k : ℕ, k ≤ 835 ∧ Nat.Prime (k * sigma 835 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 835 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_836 (_h1 : 1 ≤ 836) :
    ∃ k : ℕ, k ≤ 836 ∧ Nat.Prime (k * sigma 836 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 836 = 1680 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_837 (_h1 : 1 ≤ 837) :
    ∃ k : ℕ, k ≤ 837 ∧ Nat.Prime (k * sigma 837 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 837 = 1280 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_838 (_h1 : 1 ≤ 838) :
    ∃ k : ℕ, k ≤ 838 ∧ Nat.Prime (k * sigma 838 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 838 = 1260 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_839 (_h1 : 1 ≤ 839) :
    ∃ k : ℕ, k ≤ 839 ∧ Nat.Prime (k * sigma 839 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 839 = 840 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_840 (_h1 : 1 ≤ 840) :
    ∃ k : ℕ, k ≤ 840 ∧ Nat.Prime (k * sigma 840 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 840 = 2880 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_841 (_h1 : 1 ≤ 841) :
    ∃ k : ℕ, k ≤ 841 ∧ Nat.Prime (k * sigma 841 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 841 = 871 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_842 (_h1 : 1 ≤ 842) :
    ∃ k : ℕ, k ≤ 842 ∧ Nat.Prime (k * sigma 842 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 842 = 1266 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_843 (_h1 : 1 ≤ 843) :
    ∃ k : ℕ, k ≤ 843 ∧ Nat.Prime (k * sigma 843 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 843 = 1128 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_844 (_h1 : 1 ≤ 844) :
    ∃ k : ℕ, k ≤ 844 ∧ Nat.Prime (k * sigma 844 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 844 = 1484 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_845 (_h1 : 1 ≤ 845) :
    ∃ k : ℕ, k ≤ 845 ∧ Nat.Prime (k * sigma 845 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 845 = 1098 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_846 (_h1 : 1 ≤ 846) :
    ∃ k : ℕ, k ≤ 846 ∧ Nat.Prime (k * sigma 846 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 846 = 1872 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_847 (_h1 : 1 ≤ 847) :
    ∃ k : ℕ, k ≤ 847 ∧ Nat.Prime (k * sigma 847 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 847 = 1064 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_848 (_h1 : 1 ≤ 848) :
    ∃ k : ℕ, k ≤ 848 ∧ Nat.Prime (k * sigma 848 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 848 = 1674 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_849 (_h1 : 1 ≤ 849) :
    ∃ k : ℕ, k ≤ 849 ∧ Nat.Prime (k * sigma 849 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 849 = 1136 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_850 (_h1 : 1 ≤ 850) :
    ∃ k : ℕ, k ≤ 850 ∧ Nat.Prime (k * sigma 850 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 850 = 1674 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_851 (_h1 : 1 ≤ 851) :
    ∃ k : ℕ, k ≤ 851 ∧ Nat.Prime (k * sigma 851 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 851 = 912 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_852 (_h1 : 1 ≤ 852) :
    ∃ k : ℕ, k ≤ 852 ∧ Nat.Prime (k * sigma 852 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 852 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_853 (_h1 : 1 ≤ 853) :
    ∃ k : ℕ, k ≤ 853 ∧ Nat.Prime (k * sigma 853 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 853 = 854 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_854 (_h1 : 1 ≤ 854) :
    ∃ k : ℕ, k ≤ 854 ∧ Nat.Prime (k * sigma 854 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 854 = 1488 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_855 (_h1 : 1 ≤ 855) :
    ∃ k : ℕ, k ≤ 855 ∧ Nat.Prime (k * sigma 855 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 855 = 1560 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_856 (_h1 : 1 ≤ 856) :
    ∃ k : ℕ, k ≤ 856 ∧ Nat.Prime (k * sigma 856 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 856 = 1620 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_857 (_h1 : 1 ≤ 857) :
    ∃ k : ℕ, k ≤ 857 ∧ Nat.Prime (k * sigma 857 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 857 = 858 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_858 (_h1 : 1 ≤ 858) :
    ∃ k : ℕ, k ≤ 858 ∧ Nat.Prime (k * sigma 858 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 858 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_859 (_h1 : 1 ≤ 859) :
    ∃ k : ℕ, k ≤ 859 ∧ Nat.Prime (k * sigma 859 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 859 = 860 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_860 (_h1 : 1 ≤ 860) :
    ∃ k : ℕ, k ≤ 860 ∧ Nat.Prime (k * sigma 860 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 860 = 1848 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_861 (_h1 : 1 ≤ 861) :
    ∃ k : ℕ, k ≤ 861 ∧ Nat.Prime (k * sigma 861 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 861 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_862 (_h1 : 1 ≤ 862) :
    ∃ k : ℕ, k ≤ 862 ∧ Nat.Prime (k * sigma 862 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 862 = 1296 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_863 (_h1 : 1 ≤ 863) :
    ∃ k : ℕ, k ≤ 863 ∧ Nat.Prime (k * sigma 863 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 863 = 864 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_864 (_h1 : 1 ≤ 864) :
    ∃ k : ℕ, k ≤ 864 ∧ Nat.Prime (k * sigma 864 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 864 = 2520 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_865 (_h1 : 1 ≤ 865) :
    ∃ k : ℕ, k ≤ 865 ∧ Nat.Prime (k * sigma 865 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 865 = 1044 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_866 (_h1 : 1 ≤ 866) :
    ∃ k : ℕ, k ≤ 866 ∧ Nat.Prime (k * sigma 866 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 866 = 1302 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_867 (_h1 : 1 ≤ 867) :
    ∃ k : ℕ, k ≤ 867 ∧ Nat.Prime (k * sigma 867 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 867 = 1228 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_868 (_h1 : 1 ≤ 868) :
    ∃ k : ℕ, k ≤ 868 ∧ Nat.Prime (k * sigma 868 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 868 = 1792 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_869 (_h1 : 1 ≤ 869) :
    ∃ k : ℕ, k ≤ 869 ∧ Nat.Prime (k * sigma 869 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 869 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_870 (_h1 : 1 ≤ 870) :
    ∃ k : ℕ, k ≤ 870 ∧ Nat.Prime (k * sigma 870 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 870 = 2160 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_871 (_h1 : 1 ≤ 871) :
    ∃ k : ℕ, k ≤ 871 ∧ Nat.Prime (k * sigma 871 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 871 = 952 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_872 (_h1 : 1 ≤ 872) :
    ∃ k : ℕ, k ≤ 872 ∧ Nat.Prime (k * sigma 872 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 872 = 1650 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_873 (_h1 : 1 ≤ 873) :
    ∃ k : ℕ, k ≤ 873 ∧ Nat.Prime (k * sigma 873 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 873 = 1274 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_874 (_h1 : 1 ≤ 874) :
    ∃ k : ℕ, k ≤ 874 ∧ Nat.Prime (k * sigma 874 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 874 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_875 (_h1 : 1 ≤ 875) :
    ∃ k : ℕ, k ≤ 875 ∧ Nat.Prime (k * sigma 875 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 875 = 1248 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_876 (_h1 : 1 ≤ 876) :
    ∃ k : ℕ, k ≤ 876 ∧ Nat.Prime (k * sigma 876 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 876 = 2072 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_877 (_h1 : 1 ≤ 877) :
    ∃ k : ℕ, k ≤ 877 ∧ Nat.Prime (k * sigma 877 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 877 = 878 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_878 (_h1 : 1 ≤ 878) :
    ∃ k : ℕ, k ≤ 878 ∧ Nat.Prime (k * sigma 878 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 878 = 1320 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_879 (_h1 : 1 ≤ 879) :
    ∃ k : ℕ, k ≤ 879 ∧ Nat.Prime (k * sigma 879 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 879 = 1176 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_880 (_h1 : 1 ≤ 880) :
    ∃ k : ℕ, k ≤ 880 ∧ Nat.Prime (k * sigma 880 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 880 = 2232 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_881 (_h1 : 1 ≤ 881) :
    ∃ k : ℕ, k ≤ 881 ∧ Nat.Prime (k * sigma 881 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 881 = 882 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_882 (_h1 : 1 ≤ 882) :
    ∃ k : ℕ, k ≤ 882 ∧ Nat.Prime (k * sigma 882 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 882 = 2223 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_883 (_h1 : 1 ≤ 883) :
    ∃ k : ℕ, k ≤ 883 ∧ Nat.Prime (k * sigma 883 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 883 = 884 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_884 (_h1 : 1 ≤ 884) :
    ∃ k : ℕ, k ≤ 884 ∧ Nat.Prime (k * sigma 884 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 884 = 1764 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_885 (_h1 : 1 ≤ 885) :
    ∃ k : ℕ, k ≤ 885 ∧ Nat.Prime (k * sigma 885 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 885 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_886 (_h1 : 1 ≤ 886) :
    ∃ k : ℕ, k ≤ 886 ∧ Nat.Prime (k * sigma 886 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 886 = 1332 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_887 (_h1 : 1 ≤ 887) :
    ∃ k : ℕ, k ≤ 887 ∧ Nat.Prime (k * sigma 887 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 887 = 888 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_888 (_h1 : 1 ≤ 888) :
    ∃ k : ℕ, k ≤ 888 ∧ Nat.Prime (k * sigma 888 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 888 = 2280 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_889 (_h1 : 1 ≤ 889) :
    ∃ k : ℕ, k ≤ 889 ∧ Nat.Prime (k * sigma 889 + 1) := by
  refine ⟨12, by norm_num, ?_⟩
  have hs : sigma 889 = 1024 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_890 (_h1 : 1 ≤ 890) :
    ∃ k : ℕ, k ≤ 890 ∧ Nat.Prime (k * sigma 890 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 890 = 1620 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_891 (_h1 : 1 ≤ 891) :
    ∃ k : ℕ, k ≤ 891 ∧ Nat.Prime (k * sigma 891 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 891 = 1452 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_892 (_h1 : 1 ≤ 892) :
    ∃ k : ℕ, k ≤ 892 ∧ Nat.Prime (k * sigma 892 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 892 = 1568 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_893 (_h1 : 1 ≤ 893) :
    ∃ k : ℕ, k ≤ 893 ∧ Nat.Prime (k * sigma 893 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 893 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_894 (_h1 : 1 ≤ 894) :
    ∃ k : ℕ, k ≤ 894 ∧ Nat.Prime (k * sigma 894 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 894 = 1800 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_895 (_h1 : 1 ≤ 895) :
    ∃ k : ℕ, k ≤ 895 ∧ Nat.Prime (k * sigma 895 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 895 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_896 (_h1 : 1 ≤ 896) :
    ∃ k : ℕ, k ≤ 896 ∧ Nat.Prime (k * sigma 896 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 896 = 2040 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_897 (_h1 : 1 ≤ 897) :
    ∃ k : ℕ, k ≤ 897 ∧ Nat.Prime (k * sigma 897 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 897 = 1344 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_898 (_h1 : 1 ≤ 898) :
    ∃ k : ℕ, k ≤ 898 ∧ Nat.Prime (k * sigma 898 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 898 = 1350 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_899 (_h1 : 1 ≤ 899) :
    ∃ k : ℕ, k ≤ 899 ∧ Nat.Prime (k * sigma 899 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 899 = 960 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_900 (_h1 : 1 ≤ 900) :
    ∃ k : ℕ, k ≤ 900 ∧ Nat.Prime (k * sigma 900 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 900 = 2821 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_901 (_h1 : 1 ≤ 901) :
    ∃ k : ℕ, k ≤ 901 ∧ Nat.Prime (k * sigma 901 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 901 = 972 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_902 (_h1 : 1 ≤ 902) :
    ∃ k : ℕ, k ≤ 902 ∧ Nat.Prime (k * sigma 902 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 902 = 1512 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_903 (_h1 : 1 ≤ 903) :
    ∃ k : ℕ, k ≤ 903 ∧ Nat.Prime (k * sigma 903 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 903 = 1408 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_904 (_h1 : 1 ≤ 904) :
    ∃ k : ℕ, k ≤ 904 ∧ Nat.Prime (k * sigma 904 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 904 = 1710 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_905 (_h1 : 1 ≤ 905) :
    ∃ k : ℕ, k ≤ 905 ∧ Nat.Prime (k * sigma 905 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 905 = 1092 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_906 (_h1 : 1 ≤ 906) :
    ∃ k : ℕ, k ≤ 906 ∧ Nat.Prime (k * sigma 906 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 906 = 1824 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_907 (_h1 : 1 ≤ 907) :
    ∃ k : ℕ, k ≤ 907 ∧ Nat.Prime (k * sigma 907 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 907 = 908 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_908 (_h1 : 1 ≤ 908) :
    ∃ k : ℕ, k ≤ 908 ∧ Nat.Prime (k * sigma 908 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 908 = 1596 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_909 (_h1 : 1 ≤ 909) :
    ∃ k : ℕ, k ≤ 909 ∧ Nat.Prime (k * sigma 909 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 909 = 1326 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_910 (_h1 : 1 ≤ 910) :
    ∃ k : ℕ, k ≤ 910 ∧ Nat.Prime (k * sigma 910 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 910 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_911 (_h1 : 1 ≤ 911) :
    ∃ k : ℕ, k ≤ 911 ∧ Nat.Prime (k * sigma 911 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 911 = 912 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_912 (_h1 : 1 ≤ 912) :
    ∃ k : ℕ, k ≤ 912 ∧ Nat.Prime (k * sigma 912 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 912 = 2480 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_913 (_h1 : 1 ≤ 913) :
    ∃ k : ℕ, k ≤ 913 ∧ Nat.Prime (k * sigma 913 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 913 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_914 (_h1 : 1 ≤ 914) :
    ∃ k : ℕ, k ≤ 914 ∧ Nat.Prime (k * sigma 914 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 914 = 1374 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_915 (_h1 : 1 ≤ 915) :
    ∃ k : ℕ, k ≤ 915 ∧ Nat.Prime (k * sigma 915 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 915 = 1488 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_916 (_h1 : 1 ≤ 916) :
    ∃ k : ℕ, k ≤ 916 ∧ Nat.Prime (k * sigma 916 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 916 = 1610 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_917 (_h1 : 1 ≤ 917) :
    ∃ k : ℕ, k ≤ 917 ∧ Nat.Prime (k * sigma 917 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 917 = 1056 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_918 (_h1 : 1 ≤ 918) :
    ∃ k : ℕ, k ≤ 918 ∧ Nat.Prime (k * sigma 918 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 918 = 2160 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_919 (_h1 : 1 ≤ 919) :
    ∃ k : ℕ, k ≤ 919 ∧ Nat.Prime (k * sigma 919 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 919 = 920 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_920 (_h1 : 1 ≤ 920) :
    ∃ k : ℕ, k ≤ 920 ∧ Nat.Prime (k * sigma 920 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 920 = 2160 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_921 (_h1 : 1 ≤ 921) :
    ∃ k : ℕ, k ≤ 921 ∧ Nat.Prime (k * sigma 921 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 921 = 1232 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_922 (_h1 : 1 ≤ 922) :
    ∃ k : ℕ, k ≤ 922 ∧ Nat.Prime (k * sigma 922 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 922 = 1386 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_923 (_h1 : 1 ≤ 923) :
    ∃ k : ℕ, k ≤ 923 ∧ Nat.Prime (k * sigma 923 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 923 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_924 (_h1 : 1 ≤ 924) :
    ∃ k : ℕ, k ≤ 924 ∧ Nat.Prime (k * sigma 924 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 924 = 2688 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_925 (_h1 : 1 ≤ 925) :
    ∃ k : ℕ, k ≤ 925 ∧ Nat.Prime (k * sigma 925 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 925 = 1178 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_926 (_h1 : 1 ≤ 926) :
    ∃ k : ℕ, k ≤ 926 ∧ Nat.Prime (k * sigma 926 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 926 = 1392 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_927 (_h1 : 1 ≤ 927) :
    ∃ k : ℕ, k ≤ 927 ∧ Nat.Prime (k * sigma 927 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 927 = 1352 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_928 (_h1 : 1 ≤ 928) :
    ∃ k : ℕ, k ≤ 928 ∧ Nat.Prime (k * sigma 928 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 928 = 1890 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_929 (_h1 : 1 ≤ 929) :
    ∃ k : ℕ, k ≤ 929 ∧ Nat.Prime (k * sigma 929 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 929 = 930 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_930 (_h1 : 1 ≤ 930) :
    ∃ k : ℕ, k ≤ 930 ∧ Nat.Prime (k * sigma 930 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 930 = 2304 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_931 (_h1 : 1 ≤ 931) :
    ∃ k : ℕ, k ≤ 931 ∧ Nat.Prime (k * sigma 931 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 931 = 1140 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_932 (_h1 : 1 ≤ 932) :
    ∃ k : ℕ, k ≤ 932 ∧ Nat.Prime (k * sigma 932 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 932 = 1638 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_933 (_h1 : 1 ≤ 933) :
    ∃ k : ℕ, k ≤ 933 ∧ Nat.Prime (k * sigma 933 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 933 = 1248 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_934 (_h1 : 1 ≤ 934) :
    ∃ k : ℕ, k ≤ 934 ∧ Nat.Prime (k * sigma 934 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 934 = 1404 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_935 (_h1 : 1 ≤ 935) :
    ∃ k : ℕ, k ≤ 935 ∧ Nat.Prime (k * sigma 935 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 935 = 1296 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_936 (_h1 : 1 ≤ 936) :
    ∃ k : ℕ, k ≤ 936 ∧ Nat.Prime (k * sigma 936 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 936 = 2730 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_937 (_h1 : 1 ≤ 937) :
    ∃ k : ℕ, k ≤ 937 ∧ Nat.Prime (k * sigma 937 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 937 = 938 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_938 (_h1 : 1 ≤ 938) :
    ∃ k : ℕ, k ≤ 938 ∧ Nat.Prime (k * sigma 938 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 938 = 1632 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_939 (_h1 : 1 ≤ 939) :
    ∃ k : ℕ, k ≤ 939 ∧ Nat.Prime (k * sigma 939 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 939 = 1256 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_940 (_h1 : 1 ≤ 940) :
    ∃ k : ℕ, k ≤ 940 ∧ Nat.Prime (k * sigma 940 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 940 = 2016 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_941 (_h1 : 1 ≤ 941) :
    ∃ k : ℕ, k ≤ 941 ∧ Nat.Prime (k * sigma 941 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 941 = 942 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_942 (_h1 : 1 ≤ 942) :
    ∃ k : ℕ, k ≤ 942 ∧ Nat.Prime (k * sigma 942 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 942 = 1896 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_943 (_h1 : 1 ≤ 943) :
    ∃ k : ℕ, k ≤ 943 ∧ Nat.Prime (k * sigma 943 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 943 = 1008 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_944 (_h1 : 1 ≤ 944) :
    ∃ k : ℕ, k ≤ 944 ∧ Nat.Prime (k * sigma 944 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 944 = 1860 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_945 (_h1 : 1 ≤ 945) :
    ∃ k : ℕ, k ≤ 945 ∧ Nat.Prime (k * sigma 945 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 945 = 1920 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_946 (_h1 : 1 ≤ 946) :
    ∃ k : ℕ, k ≤ 946 ∧ Nat.Prime (k * sigma 946 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 946 = 1584 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_947 (_h1 : 1 ≤ 947) :
    ∃ k : ℕ, k ≤ 947 ∧ Nat.Prime (k * sigma 947 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 947 = 948 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_948 (_h1 : 1 ≤ 948) :
    ∃ k : ℕ, k ≤ 948 ∧ Nat.Prime (k * sigma 948 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 948 = 2240 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_949 (_h1 : 1 ≤ 949) :
    ∃ k : ℕ, k ≤ 949 ∧ Nat.Prime (k * sigma 949 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 949 = 1036 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_950 (_h1 : 1 ≤ 950) :
    ∃ k : ℕ, k ≤ 950 ∧ Nat.Prime (k * sigma 950 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 950 = 1860 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_951 (_h1 : 1 ≤ 951) :
    ∃ k : ℕ, k ≤ 951 ∧ Nat.Prime (k * sigma 951 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 951 = 1272 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_952 (_h1 : 1 ≤ 952) :
    ∃ k : ℕ, k ≤ 952 ∧ Nat.Prime (k * sigma 952 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 952 = 2160 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_953 (_h1 : 1 ≤ 953) :
    ∃ k : ℕ, k ≤ 953 ∧ Nat.Prime (k * sigma 953 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 953 = 954 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_954 (_h1 : 1 ≤ 954) :
    ∃ k : ℕ, k ≤ 954 ∧ Nat.Prime (k * sigma 954 + 1) := by
  refine ⟨5, by norm_num, ?_⟩
  have hs : sigma 954 = 2106 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_955 (_h1 : 1 ≤ 955) :
    ∃ k : ℕ, k ≤ 955 ∧ Nat.Prime (k * sigma 955 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 955 = 1152 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_956 (_h1 : 1 ≤ 956) :
    ∃ k : ℕ, k ≤ 956 ∧ Nat.Prime (k * sigma 956 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 956 = 1680 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_957 (_h1 : 1 ≤ 957) :
    ∃ k : ℕ, k ≤ 957 ∧ Nat.Prime (k * sigma 957 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 957 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_958 (_h1 : 1 ≤ 958) :
    ∃ k : ℕ, k ≤ 958 ∧ Nat.Prime (k * sigma 958 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 958 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_959 (_h1 : 1 ≤ 959) :
    ∃ k : ℕ, k ≤ 959 ∧ Nat.Prime (k * sigma 959 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 959 = 1104 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_960 (_h1 : 1 ≤ 960) :
    ∃ k : ℕ, k ≤ 960 ∧ Nat.Prime (k * sigma 960 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 960 = 3048 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_961 (_h1 : 1 ≤ 961) :
    ∃ k : ℕ, k ≤ 961 ∧ Nat.Prime (k * sigma 961 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 961 = 993 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_962 (_h1 : 1 ≤ 962) :
    ∃ k : ℕ, k ≤ 962 ∧ Nat.Prime (k * sigma 962 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 962 = 1596 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_963 (_h1 : 1 ≤ 963) :
    ∃ k : ℕ, k ≤ 963 ∧ Nat.Prime (k * sigma 963 + 1) := by
  refine ⟨7, by norm_num, ?_⟩
  have hs : sigma 963 = 1404 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_964 (_h1 : 1 ≤ 964) :
    ∃ k : ℕ, k ≤ 964 ∧ Nat.Prime (k * sigma 964 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 964 = 1694 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_965 (_h1 : 1 ≤ 965) :
    ∃ k : ℕ, k ≤ 965 ∧ Nat.Prime (k * sigma 965 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 965 = 1164 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_966 (_h1 : 1 ≤ 966) :
    ∃ k : ℕ, k ≤ 966 ∧ Nat.Prime (k * sigma 966 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 966 = 2304 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_967 (_h1 : 1 ≤ 967) :
    ∃ k : ℕ, k ≤ 967 ∧ Nat.Prime (k * sigma 967 + 1) := by
  refine ⟨9, by norm_num, ?_⟩
  have hs : sigma 967 = 968 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_968 (_h1 : 1 ≤ 968) :
    ∃ k : ℕ, k ≤ 968 ∧ Nat.Prime (k * sigma 968 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 968 = 1995 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_969 (_h1 : 1 ≤ 969) :
    ∃ k : ℕ, k ≤ 969 ∧ Nat.Prime (k * sigma 969 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 969 = 1440 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_970 (_h1 : 1 ≤ 970) :
    ∃ k : ℕ, k ≤ 970 ∧ Nat.Prime (k * sigma 970 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 970 = 1764 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_971 (_h1 : 1 ≤ 971) :
    ∃ k : ℕ, k ≤ 971 ∧ Nat.Prime (k * sigma 971 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 971 = 972 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_972 (_h1 : 1 ≤ 972) :
    ∃ k : ℕ, k ≤ 972 ∧ Nat.Prime (k * sigma 972 + 1) := by
  refine ⟨1, by norm_num, ?_⟩
  have hs : sigma 972 = 2548 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_973 (_h1 : 1 ≤ 973) :
    ∃ k : ℕ, k ≤ 973 ∧ Nat.Prime (k * sigma 973 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 973 = 1120 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_974 (_h1 : 1 ≤ 974) :
    ∃ k : ℕ, k ≤ 974 ∧ Nat.Prime (k * sigma 974 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 974 = 1464 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_975 (_h1 : 1 ≤ 975) :
    ∃ k : ℕ, k ≤ 975 ∧ Nat.Prime (k * sigma 975 + 1) := by
  refine ⟨3, by norm_num, ?_⟩
  have hs : sigma 975 = 1736 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_976 (_h1 : 1 ≤ 976) :
    ∃ k : ℕ, k ≤ 976 ∧ Nat.Prime (k * sigma 976 + 1) := by
  refine ⟨8, by norm_num, ?_⟩
  have hs : sigma 976 = 1922 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_977 (_h1 : 1 ≤ 977) :
    ∃ k : ℕ, k ≤ 977 ∧ Nat.Prime (k * sigma 977 + 1) := by
  refine ⟨6, by norm_num, ?_⟩
  have hs : sigma 977 = 978 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_978 (_h1 : 1 ≤ 978) :
    ∃ k : ℕ, k ≤ 978 ∧ Nat.Prime (k * sigma 978 + 1) := by
  refine ⟨4, by norm_num, ?_⟩
  have hs : sigma 978 = 1968 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_979 (_h1 : 1 ≤ 979) :
    ∃ k : ℕ, k ≤ 979 ∧ Nat.Prime (k * sigma 979 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 979 = 1080 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num
private theorem exists_980 (_h1 : 1 ≤ 980) :
    ∃ k : ℕ, k ≤ 980 ∧ Nat.Prime (k * sigma 980 + 1) := by
  refine ⟨2, by norm_num, ?_⟩
  have hs : sigma 980 = 2394 := by set_option maxRecDepth 100000 in decide
  rw [hs]
  norm_num

private theorem block_831_855 (n : ℕ) (hlo : 831 ≤ n) (hhi : n ≤ 855) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_851 h0
  · exact exists_852 h0
  · exact exists_853 h0
  · exact exists_854 h0
  · exact exists_855 h0
private theorem block_856_880 (n : ℕ) (hlo : 856 ≤ n) (hhi : n ≤ 880) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_876 h0
  · exact exists_877 h0
  · exact exists_878 h0
  · exact exists_879 h0
  · exact exists_880 h0
private theorem block_881_905 (n : ℕ) (hlo : 881 ≤ n) (hhi : n ≤ 905) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_901 h0
  · exact exists_902 h0
  · exact exists_903 h0
  · exact exists_904 h0
  · exact exists_905 h0
private theorem block_906_930 (n : ℕ) (hlo : 906 ≤ n) (hhi : n ≤ 930) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_926 h0
  · exact exists_927 h0
  · exact exists_928 h0
  · exact exists_929 h0
  · exact exists_930 h0
private theorem block_931_955 (n : ℕ) (hlo : 931 ≤ n) (hhi : n ≤ 955) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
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
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
private theorem block_956_980 (n : ℕ) (hlo : 956 ≤ n) (hhi : n ≤ 980) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  interval_cases n
  · exact exists_956 h0
  · exact exists_957 h0
  · exact exists_958 h0
  · exact exists_959 h0
  · exact exists_960 h0
  · exact exists_961 h0
  · exact exists_962 h0
  · exact exists_963 h0
  · exact exists_964 h0
  · exact exists_965 h0
  · exact exists_966 h0
  · exact exists_967 h0
  · exact exists_968 h0
  · exact exists_969 h0
  · exact exists_970 h0
  · exact exists_971 h0
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0

private theorem of_range (n : ℕ) (hlo : 831 ≤ n) (hN : n ≤ 980) (h0 : 1 ≤ n) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1) := by
  rcases Nat.lt_or_ge n 856 with h856 | h856
  · exact block_831_855 n hlo (Nat.lt_succ_iff.mp h856) h0
  rcases Nat.lt_or_ge n 881 with h881 | h881
  · exact block_856_880 n h856 (Nat.lt_succ_iff.mp h881) h0
  rcases Nat.lt_or_ge n 906 with h906 | h906
  · exact block_881_905 n h881 (Nat.lt_succ_iff.mp h906) h0
  rcases Nat.lt_or_ge n 931 with h931 | h931
  · exact block_906_930 n h906 (Nat.lt_succ_iff.mp h931) h0
  rcases Nat.lt_or_ge n 956 with h956 | h956
  · exact block_931_955 n h931 (Nat.lt_succ_iff.mp h956) h0
  exact block_956_980 n h956 hN h0

def H1 : Prop := ∀ n : ℕ, 830 < n → n ≤ 980 → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

def H2 : Prop := ∀ n : ℕ, 980 < n → 1 ≤ n → ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * sigma n + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 831 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 980
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a072341_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

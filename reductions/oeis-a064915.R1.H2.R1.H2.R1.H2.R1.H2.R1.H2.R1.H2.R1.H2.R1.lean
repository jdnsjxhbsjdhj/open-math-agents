import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 980 (cases in [831, 980]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_831 (hd : (¬ 5 ∣ 831)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 831 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_832 (hd : (¬ 5 ∣ 832)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 832 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_833 (hd : (¬ 5 ∣ 833)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 833 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_834 (hd : (¬ 5 ∣ 834)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 834 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_835 (hd : (¬ 5 ∣ 835)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 835 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_836 (hd : (¬ 5 ∣ 836)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 836 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_837 (hd : (¬ 5 ∣ 837)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 837 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_838 (hd : (¬ 5 ∣ 838)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 838 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_839 (hd : (¬ 5 ∣ 839)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 839 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_840 (hd : (¬ 5 ∣ 840)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 840 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_841 (hd : (¬ 5 ∣ 841)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 841 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_842 (hd : (¬ 5 ∣ 842)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 842 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_843 (hd : (¬ 5 ∣ 843)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 843 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_844 (hd : (¬ 5 ∣ 844)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 844 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_845 (hd : (¬ 5 ∣ 845)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 845 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_846 (hd : (¬ 5 ∣ 846)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 846 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_847 (hd : (¬ 5 ∣ 847)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 847 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_848 (hd : (¬ 5 ∣ 848)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 848 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_849 (hd : (¬ 5 ∣ 849)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 849 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_850 (hd : (¬ 5 ∣ 850)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 850 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_851 (hd : (¬ 5 ∣ 851)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 851 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_852 (hd : (¬ 5 ∣ 852)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 852 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_853 (hd : (¬ 5 ∣ 853)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 853 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_854 (hd : (¬ 5 ∣ 854)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 854 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_855 (hd : (¬ 5 ∣ 855)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 855 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_856 (hd : (¬ 5 ∣ 856)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 856 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_857 (hd : (¬ 5 ∣ 857)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 857 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_858 (hd : (¬ 5 ∣ 858)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 858 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_859 (hd : (¬ 5 ∣ 859)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 859 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_860 (hd : (¬ 5 ∣ 860)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 860 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_861 (hd : (¬ 5 ∣ 861)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 861 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_862 (hd : (¬ 5 ∣ 862)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 862 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_863 (hd : (¬ 5 ∣ 863)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 863 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_864 (hd : (¬ 5 ∣ 864)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 864 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_865 (hd : (¬ 5 ∣ 865)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 865 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_866 (hd : (¬ 5 ∣ 866)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 866 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_867 (hd : (¬ 5 ∣ 867)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 867 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_868 (hd : (¬ 5 ∣ 868)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 868 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_869 (hd : (¬ 5 ∣ 869)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 869 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_870 (hd : (¬ 5 ∣ 870)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 870 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_871 (hd : (¬ 5 ∣ 871)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 871 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_872 (hd : (¬ 5 ∣ 872)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 872 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_873 (hd : (¬ 5 ∣ 873)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 873 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_874 (hd : (¬ 5 ∣ 874)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 874 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_875 (hd : (¬ 5 ∣ 875)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 875 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_876 (hd : (¬ 5 ∣ 876)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 876 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_877 (hd : (¬ 5 ∣ 877)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 877 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_878 (hd : (¬ 5 ∣ 878)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 878 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_879 (hd : (¬ 5 ∣ 879)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 879 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_880 (hd : (¬ 5 ∣ 880)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 880 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_881 (hd : (¬ 5 ∣ 881)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 881 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_882 (hd : (¬ 5 ∣ 882)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 882 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_883 (hd : (¬ 5 ∣ 883)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 883 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_884 (hd : (¬ 5 ∣ 884)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 884 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_885 (hd : (¬ 5 ∣ 885)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 885 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_886 (hd : (¬ 5 ∣ 886)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 886 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_887 (hd : (¬ 5 ∣ 887)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 887 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_888 (hd : (¬ 5 ∣ 888)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 888 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_889 (hd : (¬ 5 ∣ 889)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 889 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_890 (hd : (¬ 5 ∣ 890)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 890 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_891 (hd : (¬ 5 ∣ 891)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 891 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_892 (hd : (¬ 5 ∣ 892)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 892 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_893 (hd : (¬ 5 ∣ 893)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 893 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_894 (hd : (¬ 5 ∣ 894)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 894 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_895 (hd : (¬ 5 ∣ 895)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 895 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_896 (hd : (¬ 5 ∣ 896)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 896 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_897 (hd : (¬ 5 ∣ 897)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 897 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_898 (hd : (¬ 5 ∣ 898)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 898 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_899 (hd : (¬ 5 ∣ 899)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 899 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_900 (hd : (¬ 5 ∣ 900)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 900 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_901 (hd : (¬ 5 ∣ 901)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 901 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_902 (hd : (¬ 5 ∣ 902)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 902 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_903 (hd : (¬ 5 ∣ 903)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 903 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_904 (hd : (¬ 5 ∣ 904)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 904 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_905 (hd : (¬ 5 ∣ 905)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 905 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_906 (hd : (¬ 5 ∣ 906)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 906 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_907 (hd : (¬ 5 ∣ 907)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 907 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_908 (hd : (¬ 5 ∣ 908)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 908 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_909 (hd : (¬ 5 ∣ 909)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 909 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_910 (hd : (¬ 5 ∣ 910)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 910 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_911 (hd : (¬ 5 ∣ 911)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 911 - q * 25).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_912 (hd : (¬ 5 ∣ 912)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 912 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_913 (hd : (¬ 5 ∣ 913)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 913 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_914 (hd : (¬ 5 ∣ 914)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 914 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_915 (hd : (¬ 5 ∣ 915)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 915 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_916 (hd : (¬ 5 ∣ 916)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 916 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_917 (hd : (¬ 5 ∣ 917)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 917 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_918 (hd : (¬ 5 ∣ 918)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 918 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_919 (hd : (¬ 5 ∣ 919)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 919 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_920 (hd : (¬ 5 ∣ 920)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 920 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_921 (hd : (¬ 5 ∣ 921)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 921 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_922 (hd : (¬ 5 ∣ 922)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 922 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_923 (hd : (¬ 5 ∣ 923)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 923 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_924 (hd : (¬ 5 ∣ 924)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 924 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_925 (hd : (¬ 5 ∣ 925)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 925 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_926 (hd : (¬ 5 ∣ 926)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 926 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_927 (hd : (¬ 5 ∣ 927)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 927 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_928 (hd : (¬ 5 ∣ 928)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 928 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_929 (hd : (¬ 5 ∣ 929)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 929 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_930 (hd : (¬ 5 ∣ 930)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 930 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_931 (hd : (¬ 5 ∣ 931)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 931 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_932 (hd : (¬ 5 ∣ 932)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 932 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_933 (hd : (¬ 5 ∣ 933)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 933 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_934 (hd : (¬ 5 ∣ 934)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 934 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_935 (hd : (¬ 5 ∣ 935)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 935 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_936 (hd : (¬ 5 ∣ 936)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 936 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_937 (hd : (¬ 5 ∣ 937)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 937 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_938 (hd : (¬ 5 ∣ 938)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 938 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_939 (hd : (¬ 5 ∣ 939)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 939 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_940 (hd : (¬ 5 ∣ 940)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 940 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_941 (hd : (¬ 5 ∣ 941)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 941 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_942 (hd : (¬ 5 ∣ 942)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 942 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_943 (hd : (¬ 5 ∣ 943)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 943 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_944 (hd : (¬ 5 ∣ 944)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 944 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_945 (hd : (¬ 5 ∣ 945)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 945 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_946 (hd : (¬ 5 ∣ 946)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 946 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_947 (hd : (¬ 5 ∣ 947)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 947 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_948 (hd : (¬ 5 ∣ 948)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 948 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_949 (hd : (¬ 5 ∣ 949)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 949 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_950 (hd : (¬ 5 ∣ 950)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 950 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_951 (hd : (¬ 5 ∣ 951)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 951 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_952 (hd : (¬ 5 ∣ 952)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 952 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_953 (hd : (¬ 5 ∣ 953)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 953 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_954 (hd : (¬ 5 ∣ 954)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 954 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_955 (hd : (¬ 5 ∣ 955)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 955 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_956 (hd : (¬ 5 ∣ 956)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 956 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_957 (hd : (¬ 5 ∣ 957)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 957 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_958 (hd : (¬ 5 ∣ 958)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 958 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_959 (hd : (¬ 5 ∣ 959)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 959 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_960 (hd : (¬ 5 ∣ 960)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 960 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_961 (hd : (¬ 5 ∣ 961)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 961 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_962 (hd : (¬ 5 ∣ 962)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 962 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_963 (hd : (¬ 5 ∣ 963)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 963 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_964 (hd : (¬ 5 ∣ 964)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 964 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_965 (hd : (¬ 5 ∣ 965)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 965 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_966 (hd : (¬ 5 ∣ 966)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 966 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_967 (hd : (¬ 5 ∣ 967)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 967 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_968 (hd : (¬ 5 ∣ 968)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 968 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_969 (hd : (¬ 5 ∣ 969)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 969 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_970 (hd : (¬ 5 ∣ 970)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 970 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_971 (hd : (¬ 5 ∣ 971)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 971 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_972 (hd : (¬ 5 ∣ 972)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 972 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_973 (hd : (¬ 5 ∣ 973)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 973 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_974 (hd : (¬ 5 ∣ 974)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 974 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_975 (hd : (¬ 5 ∣ 975)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 975 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_976 (hd : (¬ 5 ∣ 976)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 976 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_977 (hd : (¬ 5 ∣ 977)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 977 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_978 (hd : (¬ 5 ∣ 978)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 978 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_979 (hd : (¬ 5 ∣ 979)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 979 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_980 (hd : (¬ 5 ∣ 980)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 980 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_831_855 (m : ℕ) (hlo : 831 ≤ m) (hhi : m ≤ 855) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_856_880 (m : ℕ) (hlo : 856 ≤ m) (hhi : m ≤ 880) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_881_905 (m : ℕ) (hlo : 881 ≤ m) (hhi : m ≤ 905) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_906_930 (m : ℕ) (hlo : 906 ≤ m) (hhi : m ≤ 930) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_931_955 (m : ℕ) (hlo : 931 ≤ m) (hhi : m ≤ 955) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
private theorem block_956_980 (m : ℕ) (hlo : 956 ≤ m) (hhi : m ≤ 980) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 831 ≤ m) (hN : m ≤ 980) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 856 with h856 | h856
  · exact block_831_855 m hlo (Nat.lt_succ_iff.mp h856) h0
  rcases Nat.lt_or_ge m 881 with h881 | h881
  · exact block_856_880 m h856 (Nat.lt_succ_iff.mp h881) h0
  rcases Nat.lt_or_ge m 906 with h906 | h906
  · exact block_881_905 m h881 (Nat.lt_succ_iff.mp h906) h0
  rcases Nat.lt_or_ge m 931 with h931 | h931
  · exact block_906_930 m h906 (Nat.lt_succ_iff.mp h931) h0
  rcases Nat.lt_or_ge m 956 with h956 | h956
  · exact block_931_955 m h931 (Nat.lt_succ_iff.mp h956) h0
  exact block_956_980 m h956 hN h0

def H1 : Prop := ∀ m : ℕ, 830 < m → m ≤ 980 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 980 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 831 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 980
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

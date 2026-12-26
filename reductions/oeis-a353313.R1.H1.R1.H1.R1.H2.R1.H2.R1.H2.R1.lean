import OMAReductions.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H1.R1.H1.R1.H2.R1.H2.R1 at n = 1000 (cases in [851, 1000]). -/

namespace OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_851 (hr : 851 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 851 ∧ step^[p] (step^[t] 851) = step^[t] 851 :=
  absurd hr (by decide)
private theorem exists_852 (hr : 852 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 852 ∧ step^[p] (step^[t] 852) = step^[t] 852 :=
  absurd hr (by decide)
private theorem exists_853 (hr : 853 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 853 ∧ step^[p] (step^[t] 853) = step^[t] 853 :=
  absurd hr (by decide)
private theorem exists_854 (hr : 854 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 854 ∧ step^[p] (step^[t] 854) = step^[t] 854 :=
  absurd hr (by decide)
private theorem exists_855 (hr : 855 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 855 ∧ step^[p] (step^[t] 855) = step^[t] 855 :=
  absurd hr (by decide)
private theorem exists_856 (hr : 856 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 856 ∧ step^[p] (step^[t] 856) = step^[t] 856 :=
  absurd hr (by decide)
private theorem exists_857 (hr : 857 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 857 ∧ step^[p] (step^[t] 857) = step^[t] 857 :=
  absurd hr (by decide)
private theorem exists_858 (hr : 858 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 858 ∧ step^[p] (step^[t] 858) = step^[t] 858 :=
  absurd hr (by decide)
private theorem exists_859 (hr : 859 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 859 ∧ step^[p] (step^[t] 859) = step^[t] 859 :=
  absurd hr (by decide)
private theorem exists_860 (hr : 860 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 860 ∧ step^[p] (step^[t] 860) = step^[t] 860 :=
  absurd hr (by decide)
private theorem exists_861 (hr : 861 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 861 ∧ step^[p] (step^[t] 861) = step^[t] 861 :=
  absurd hr (by decide)
private theorem exists_862 (hr : 862 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 862 ∧ step^[p] (step^[t] 862) = step^[t] 862 :=
  absurd hr (by decide)
private theorem exists_863 (hr : 863 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 863 ∧ step^[p] (step^[t] 863) = step^[t] 863 :=
  absurd hr (by decide)
private theorem exists_864 (hr : 864 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 864 ∧ step^[p] (step^[t] 864) = step^[t] 864 :=
  absurd hr (by decide)
private theorem exists_865 (hr : 865 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 865 ∧ step^[p] (step^[t] 865) = step^[t] 865 :=
  absurd hr (by decide)
private theorem exists_866 (hr : 866 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 866 ∧ step^[p] (step^[t] 866) = step^[t] 866 :=
  absurd hr (by decide)
private theorem exists_867 (hr : 867 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 867 ∧ step^[p] (step^[t] 867) = step^[t] 867 :=
  absurd hr (by decide)
private theorem exists_868 (hr : 868 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 868 ∧ step^[p] (step^[t] 868) = step^[t] 868 :=
  absurd hr (by decide)
private theorem exists_869 (hr : 869 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 869 ∧ step^[p] (step^[t] 869) = step^[t] 869 :=
  absurd hr (by decide)
private theorem exists_870 (hr : 870 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 870 ∧ step^[p] (step^[t] 870) = step^[t] 870 :=
  absurd hr (by decide)
private theorem exists_871 (hr : 871 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 871 ∧ step^[p] (step^[t] 871) = step^[t] 871 :=
  absurd hr (by decide)
private theorem exists_872 (hr : 872 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 872 ∧ step^[p] (step^[t] 872) = step^[t] 872 :=
  absurd hr (by decide)
private theorem exists_873 (hr : 873 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 873 ∧ step^[p] (step^[t] 873) = step^[t] 873 :=
  absurd hr (by decide)
private theorem exists_874 (hr : 874 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 874 ∧ step^[p] (step^[t] 874) = step^[t] 874 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 874 = 3019) (by decide : step^[15] 3019 = 51909)) (step_trans (by decide : step^[15] 51909 = 7084) (by decide : step^[15] 7084 = 969))) (by decide : step^[4] 969 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_875 (hr : 875 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 875 ∧ step^[p] (step^[t] 875) = step^[t] 875 :=
  absurd hr (by decide)
private theorem exists_876 (hr : 876 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 876 ∧ step^[p] (step^[t] 876) = step^[t] 876 :=
  absurd hr (by decide)
private theorem exists_877 (hr : 877 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 877 ∧ step^[p] (step^[t] 877) = step^[t] 877 :=
  absurd hr (by decide)
private theorem exists_878 (hr : 878 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 878 ∧ step^[p] (step^[t] 878) = step^[t] 878 :=
  absurd hr (by decide)
private theorem exists_879 (hr : 879 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 879 ∧ step^[p] (step^[t] 879) = step^[t] 879 :=
  absurd hr (by decide)
private theorem exists_880 (hr : 880 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 880 ∧ step^[p] (step^[t] 880) = step^[t] 880 :=
  absurd hr (by decide)
private theorem exists_881 (hr : 881 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 881 ∧ step^[p] (step^[t] 881) = step^[t] 881 :=
  absurd hr (by decide)
private theorem exists_882 (hr : 882 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 882 ∧ step^[p] (step^[t] 882) = step^[t] 882 :=
  absurd hr (by decide)
private theorem exists_883 (hr : 883 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 883 ∧ step^[p] (step^[t] 883) = step^[t] 883 :=
  absurd hr (by decide)
private theorem exists_884 (hr : 884 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 884 ∧ step^[p] (step^[t] 884) = step^[t] 884 :=
  absurd hr (by decide)
private theorem exists_885 (hr : 885 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 885 ∧ step^[p] (step^[t] 885) = step^[t] 885 :=
  absurd hr (by decide)
private theorem exists_886 (hr : 886 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 886 ∧ step^[p] (step^[t] 886) = step^[t] 886 :=
  absurd hr (by decide)
private theorem exists_887 (hr : 887 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 887 ∧ step^[p] (step^[t] 887) = step^[t] 887 :=
  absurd hr (by decide)
private theorem exists_888 (hr : 888 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 888 ∧ step^[p] (step^[t] 888) = step^[t] 888 :=
  absurd hr (by decide)
private theorem exists_889 (hr : 889 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 889 ∧ step^[p] (step^[t] 889) = step^[t] 889 :=
  absurd hr (by decide)
private theorem exists_890 (hr : 890 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 890 ∧ step^[p] (step^[t] 890) = step^[t] 890 :=
  absurd hr (by decide)
private theorem exists_891 (hr : 891 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 891 ∧ step^[p] (step^[t] 891) = step^[t] 891 :=
  absurd hr (by decide)
private theorem exists_892 (hr : 892 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 892 ∧ step^[p] (step^[t] 892) = step^[t] 892 :=
  absurd hr (by decide)
private theorem exists_893 (hr : 893 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 893 ∧ step^[p] (step^[t] 893) = step^[t] 893 :=
  absurd hr (by decide)
private theorem exists_894 (hr : 894 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 894 ∧ step^[p] (step^[t] 894) = step^[t] 894 :=
  absurd hr (by decide)
private theorem exists_895 (hr : 895 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 895 ∧ step^[p] (step^[t] 895) = step^[t] 895 :=
  absurd hr (by decide)
private theorem exists_896 (hr : 896 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 896 ∧ step^[p] (step^[t] 896) = step^[t] 896 :=
  absurd hr (by decide)
private theorem exists_897 (hr : 897 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 897 ∧ step^[p] (step^[t] 897) = step^[t] 897 :=
  absurd hr (by decide)
private theorem exists_898 (hr : 898 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 898 ∧ step^[p] (step^[t] 898) = step^[t] 898 :=
  absurd hr (by decide)
private theorem exists_899 (hr : 899 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 899 ∧ step^[p] (step^[t] 899) = step^[t] 899 :=
  absurd hr (by decide)
private theorem exists_900 (hr : 900 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 900 ∧ step^[p] (step^[t] 900) = step^[t] 900 :=
  absurd hr (by decide)
private theorem exists_901 (hr : 901 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 901 ∧ step^[p] (step^[t] 901) = step^[t] 901 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 901 = 625) (by decide : step^[15] 625 = 90)) (by decide : step^[14] 90 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_902 (hr : 902 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 902 ∧ step^[p] (step^[t] 902) = step^[t] 902 :=
  absurd hr (by decide)
private theorem exists_903 (hr : 903 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 903 ∧ step^[p] (step^[t] 903) = step^[t] 903 :=
  absurd hr (by decide)
private theorem exists_904 (hr : 904 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 904 ∧ step^[p] (step^[t] 904) = step^[t] 904 :=
  absurd hr (by decide)
private theorem exists_905 (hr : 905 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 905 ∧ step^[p] (step^[t] 905) = step^[t] 905 :=
  absurd hr (by decide)
private theorem exists_906 (hr : 906 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 906 ∧ step^[p] (step^[t] 906) = step^[t] 906 :=
  absurd hr (by decide)
private theorem exists_907 (hr : 907 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 907 ∧ step^[p] (step^[t] 907) = step^[t] 907 :=
  absurd hr (by decide)
private theorem exists_908 (hr : 908 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 908 ∧ step^[p] (step^[t] 908) = step^[t] 908 :=
  absurd hr (by decide)
private theorem exists_909 (hr : 909 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 909 ∧ step^[p] (step^[t] 909) = step^[t] 909 :=
  absurd hr (by decide)
private theorem exists_910 (hr : 910 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 910 ∧ step^[p] (step^[t] 910) = step^[t] 910 :=
  absurd hr (by decide)
private theorem exists_911 (hr : 911 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 911 ∧ step^[p] (step^[t] 911) = step^[t] 911 :=
  absurd hr (by decide)
private theorem exists_912 (hr : 912 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 912 ∧ step^[p] (step^[t] 912) = step^[t] 912 :=
  absurd hr (by decide)
private theorem exists_913 (hr : 913 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 913 ∧ step^[p] (step^[t] 913) = step^[t] 913 :=
  absurd hr (by decide)
private theorem exists_914 (hr : 914 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 914 ∧ step^[p] (step^[t] 914) = step^[t] 914 :=
  absurd hr (by decide)
private theorem exists_915 (hr : 915 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 915 ∧ step^[p] (step^[t] 915) = step^[t] 915 :=
  absurd hr (by decide)
private theorem exists_916 (hr : 916 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 916 ∧ step^[p] (step^[t] 916) = step^[t] 916 :=
  absurd hr (by decide)
private theorem exists_917 (hr : 917 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 917 ∧ step^[p] (step^[t] 917) = step^[t] 917 :=
  absurd hr (by decide)
private theorem exists_918 (hr : 918 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 918 ∧ step^[p] (step^[t] 918) = step^[t] 918 :=
  absurd hr (by decide)
private theorem exists_919 (hr : 919 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 919 ∧ step^[p] (step^[t] 919) = step^[t] 919 :=
  absurd hr (by decide)
private theorem exists_920 (hr : 920 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 920 ∧ step^[p] (step^[t] 920) = step^[t] 920 :=
  absurd hr (by decide)
private theorem exists_921 (hr : 921 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 921 ∧ step^[p] (step^[t] 921) = step^[t] 921 :=
  absurd hr (by decide)
private theorem exists_922 (hr : 922 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 922 ∧ step^[p] (step^[t] 922) = step^[t] 922 :=
  absurd hr (by decide)
private theorem exists_923 (hr : 923 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 923 ∧ step^[p] (step^[t] 923) = step^[t] 923 :=
  absurd hr (by decide)
private theorem exists_924 (hr : 924 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 924 ∧ step^[p] (step^[t] 924) = step^[t] 924 :=
  absurd hr (by decide)
private theorem exists_925 (hr : 925 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 925 ∧ step^[p] (step^[t] 925) = step^[t] 925 :=
  absurd hr (by decide)
private theorem exists_926 (hr : 926 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 926 ∧ step^[p] (step^[t] 926) = step^[t] 926 :=
  absurd hr (by decide)
private theorem exists_927 (hr : 927 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 927 ∧ step^[p] (step^[t] 927) = step^[t] 927 :=
  absurd hr (by decide)
private theorem exists_928 (hr : 928 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 928 ∧ step^[p] (step^[t] 928) = step^[t] 928 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 928 = 15848) (by decide : step^[15] 15848 = 1349825)) (by decide : step^[5] 1349825 = 17358894)) (step_trans (step_trans (step_trans (by decide : step^[15] 17358894 = 3785) (by decide : step^[15] 3785 = 64451)) (step_trans (by decide : step^[15] 64451 = 43875) (by decide : step^[15] 43875 = 240))) (step_trans (step_trans (by decide : step^[15] 240 = 1325) (by decide : step^[15] 1325 = 22669)) (by decide : step^[13] 22669 = 17358894)))
private theorem exists_929 (hr : 929 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 929 ∧ step^[p] (step^[t] 929) = step^[t] 929 :=
  absurd hr (by decide)
private theorem exists_930 (hr : 930 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 930 ∧ step^[p] (step^[t] 930) = step^[t] 930 :=
  absurd hr (by decide)
private theorem exists_931 (hr : 931 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 931 ∧ step^[p] (step^[t] 931) = step^[t] 931 :=
  absurd hr (by decide)
private theorem exists_932 (hr : 932 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 932 ∧ step^[p] (step^[t] 932) = step^[t] 932 :=
  absurd hr (by decide)
private theorem exists_933 (hr : 933 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 933 ∧ step^[p] (step^[t] 933) = step^[t] 933 :=
  absurd hr (by decide)
private theorem exists_934 (hr : 934 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 934 ∧ step^[p] (step^[t] 934) = step^[t] 934 :=
  absurd hr (by decide)
private theorem exists_935 (hr : 935 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 935 ∧ step^[p] (step^[t] 935) = step^[t] 935 :=
  absurd hr (by decide)
private theorem exists_936 (hr : 936 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 936 ∧ step^[p] (step^[t] 936) = step^[t] 936 :=
  absurd hr (by decide)
private theorem exists_937 (hr : 937 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 937 ∧ step^[p] (step^[t] 937) = step^[t] 937 :=
  absurd hr (by decide)
private theorem exists_938 (hr : 938 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 938 ∧ step^[p] (step^[t] 938) = step^[t] 938 :=
  absurd hr (by decide)
private theorem exists_939 (hr : 939 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 939 ∧ step^[p] (step^[t] 939) = step^[t] 939 :=
  absurd hr (by decide)
private theorem exists_940 (hr : 940 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 940 ∧ step^[p] (step^[t] 940) = step^[t] 940 :=
  absurd hr (by decide)
private theorem exists_941 (hr : 941 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 941 ∧ step^[p] (step^[t] 941) = step^[t] 941 :=
  absurd hr (by decide)
private theorem exists_942 (hr : 942 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 942 ∧ step^[p] (step^[t] 942) = step^[t] 942 :=
  absurd hr (by decide)
private theorem exists_943 (hr : 943 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 943 ∧ step^[p] (step^[t] 943) = step^[t] 943 :=
  absurd hr (by decide)
private theorem exists_944 (hr : 944 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 944 ∧ step^[p] (step^[t] 944) = step^[t] 944 :=
  absurd hr (by decide)
private theorem exists_945 (hr : 945 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 945 ∧ step^[p] (step^[t] 945) = step^[t] 945 :=
  absurd hr (by decide)
private theorem exists_946 (hr : 946 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 946 ∧ step^[p] (step^[t] 946) = step^[t] 946 :=
  absurd hr (by decide)
private theorem exists_947 (hr : 947 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 947 ∧ step^[p] (step^[t] 947) = step^[t] 947 :=
  absurd hr (by decide)
private theorem exists_948 (hr : 948 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 948 ∧ step^[p] (step^[t] 948) = step^[t] 948 :=
  absurd hr (by decide)
private theorem exists_949 (hr : 949 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 949 ∧ step^[p] (step^[t] 949) = step^[t] 949 :=
  absurd hr (by decide)
private theorem exists_950 (hr : 950 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 950 ∧ step^[p] (step^[t] 950) = step^[t] 950 :=
  absurd hr (by decide)
private theorem exists_951 (hr : 951 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 951 ∧ step^[p] (step^[t] 951) = step^[t] 951 :=
  absurd hr (by decide)
private theorem exists_952 (hr : 952 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 952 ∧ step^[p] (step^[t] 952) = step^[t] 952 :=
  absurd hr (by decide)
private theorem exists_953 (hr : 953 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 953 ∧ step^[p] (step^[t] 953) = step^[t] 953 :=
  absurd hr (by decide)
private theorem exists_954 (hr : 954 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 954 ∧ step^[p] (step^[t] 954) = step^[t] 954 :=
  absurd hr (by decide)
private theorem exists_955 (hr : 955 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 955 ∧ step^[p] (step^[t] 955) = step^[t] 955 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 955 = 655) (by decide : step^[15] 655 = 451)) (step_trans (by decide : step^[15] 451 = 311) (by decide : step^[15] 311 = 5341))) (step_trans (by decide : step^[15] 5341 = 18228) (by decide : step^[14] 18228 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_956 (hr : 956 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 956 ∧ step^[p] (step^[t] 956) = step^[t] 956 :=
  absurd hr (by decide)
private theorem exists_957 (hr : 957 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 957 ∧ step^[p] (step^[t] 957) = step^[t] 957 :=
  absurd hr (by decide)
private theorem exists_958 (hr : 958 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 958 ∧ step^[p] (step^[t] 958) = step^[t] 958 :=
  absurd hr (by decide)
private theorem exists_959 (hr : 959 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 959 ∧ step^[p] (step^[t] 959) = step^[t] 959 :=
  absurd hr (by decide)
private theorem exists_960 (hr : 960 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 960 ∧ step^[p] (step^[t] 960) = step^[t] 960 :=
  absurd hr (by decide)
private theorem exists_961 (hr : 961 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 961 ∧ step^[p] (step^[t] 961) = step^[t] 961 :=
  absurd hr (by decide)
private theorem exists_962 (hr : 962 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 962 ∧ step^[p] (step^[t] 962) = step^[t] 962 :=
  absurd hr (by decide)
private theorem exists_963 (hr : 963 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 963 ∧ step^[p] (step^[t] 963) = step^[t] 963 :=
  absurd hr (by decide)
private theorem exists_964 (hr : 964 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 964 ∧ step^[p] (step^[t] 964) = step^[t] 964 :=
  absurd hr (by decide)
private theorem exists_965 (hr : 965 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 965 ∧ step^[p] (step^[t] 965) = step^[t] 965 :=
  absurd hr (by decide)
private theorem exists_966 (hr : 966 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 966 ∧ step^[p] (step^[t] 966) = step^[t] 966 :=
  absurd hr (by decide)
private theorem exists_967 (hr : 967 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 967 ∧ step^[p] (step^[t] 967) = step^[t] 967 :=
  absurd hr (by decide)
private theorem exists_968 (hr : 968 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 968 ∧ step^[p] (step^[t] 968) = step^[t] 968 :=
  absurd hr (by decide)
private theorem exists_969 (hr : 969 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 969 ∧ step^[p] (step^[t] 969) = step^[t] 969 :=
  absurd hr (by decide)
private theorem exists_970 (hr : 970 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 970 ∧ step^[p] (step^[t] 970) = step^[t] 970 :=
  absurd hr (by decide)
private theorem exists_971 (hr : 971 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 971 ∧ step^[p] (step^[t] 971) = step^[t] 971 :=
  absurd hr (by decide)
private theorem exists_972 (hr : 972 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 972 ∧ step^[p] (step^[t] 972) = step^[t] 972 :=
  absurd hr (by decide)
private theorem exists_973 (hr : 973 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 973 ∧ step^[p] (step^[t] 973) = step^[t] 973 :=
  absurd hr (by decide)
private theorem exists_974 (hr : 974 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 974 ∧ step^[p] (step^[t] 974) = step^[t] 974 :=
  absurd hr (by decide)
private theorem exists_975 (hr : 975 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 975 ∧ step^[p] (step^[t] 975) = step^[t] 975 :=
  absurd hr (by decide)
private theorem exists_976 (hr : 976 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 976 ∧ step^[p] (step^[t] 976) = step^[t] 976 :=
  absurd hr (by decide)
private theorem exists_977 (hr : 977 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 977 ∧ step^[p] (step^[t] 977) = step^[t] 977 :=
  absurd hr (by decide)
private theorem exists_978 (hr : 978 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 978 ∧ step^[p] (step^[t] 978) = step^[t] 978 :=
  absurd hr (by decide)
private theorem exists_979 (hr : 979 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 979 ∧ step^[p] (step^[t] 979) = step^[t] 979 :=
  absurd hr (by decide)
private theorem exists_980 (hr : 980 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 980 ∧ step^[p] (step^[t] 980) = step^[t] 980 :=
  absurd hr (by decide)
private theorem exists_981 (hr : 981 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 981 ∧ step^[p] (step^[t] 981) = step^[t] 981 :=
  absurd hr (by decide)
private theorem exists_982 (hr : 982 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 982 ∧ step^[p] (step^[t] 982) = step^[t] 982 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 982 = 16784) (by decide : step^[15] 16784 = 57159)) (step_trans (by decide : step^[15] 57159 = 39059) (by decide : step^[15] 39059 = 132950))) (step_trans (by decide : step^[15] 132950 = 29) (by decide : step^[3] 29 = 144))) (by decide : step^[6] 144 = 144)
private theorem exists_983 (hr : 983 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 983 ∧ step^[p] (step^[t] 983) = step^[t] 983 :=
  absurd hr (by decide)
private theorem exists_984 (hr : 984 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 984 ∧ step^[p] (step^[t] 984) = step^[t] 984 :=
  absurd hr (by decide)
private theorem exists_985 (hr : 985 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 985 ∧ step^[p] (step^[t] 985) = step^[t] 985 :=
  absurd hr (by decide)
private theorem exists_986 (hr : 986 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 986 ∧ step^[p] (step^[t] 986) = step^[t] 986 :=
  absurd hr (by decide)
private theorem exists_987 (hr : 987 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 987 ∧ step^[p] (step^[t] 987) = step^[t] 987 :=
  absurd hr (by decide)
private theorem exists_988 (hr : 988 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 988 ∧ step^[p] (step^[t] 988) = step^[t] 988 :=
  absurd hr (by decide)
private theorem exists_989 (hr : 989 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 989 ∧ step^[p] (step^[t] 989) = step^[t] 989 :=
  absurd hr (by decide)
private theorem exists_990 (hr : 990 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 990 ∧ step^[p] (step^[t] 990) = step^[t] 990 :=
  absurd hr (by decide)
private theorem exists_991 (hr : 991 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 991 ∧ step^[p] (step^[t] 991) = step^[t] 991 :=
  absurd hr (by decide)
private theorem exists_992 (hr : 992 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 992 ∧ step^[p] (step^[t] 992) = step^[t] 992 :=
  absurd hr (by decide)
private theorem exists_993 (hr : 993 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 993 ∧ step^[p] (step^[t] 993) = step^[t] 993 :=
  absurd hr (by decide)
private theorem exists_994 (hr : 994 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 994 ∧ step^[p] (step^[t] 994) = step^[t] 994 :=
  absurd hr (by decide)
private theorem exists_995 (hr : 995 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 995 ∧ step^[p] (step^[t] 995) = step^[t] 995 :=
  absurd hr (by decide)
private theorem exists_996 (hr : 996 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 996 ∧ step^[p] (step^[t] 996) = step^[t] 996 :=
  absurd hr (by decide)
private theorem exists_997 (hr : 997 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 997 ∧ step^[p] (step^[t] 997) = step^[t] 997 :=
  absurd hr (by decide)
private theorem exists_998 (hr : 998 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 998 ∧ step^[p] (step^[t] 998) = step^[t] 998 :=
  absurd hr (by decide)
private theorem exists_999 (hr : 999 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 999 ∧ step^[p] (step^[t] 999) = step^[t] 999 :=
  absurd hr (by decide)
private theorem exists_1000 (hr : 1000 % 27 = 10) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1000 ∧ step^[p] (step^[t] 1000) = step^[t] 1000 :=
  absurd hr (by decide)

private theorem block_851_875 (n : ℕ) (hlo : 851 ≤ n) (hhi : n ≤ 875) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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
private theorem block_876_900 (n : ℕ) (hlo : 876 ≤ n) (hhi : n ≤ 900) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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
private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_951 h0
  · exact exists_952 h0
  · exact exists_953 h0
  · exact exists_954 h0
  · exact exists_955 h0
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_976 h0
  · exact exists_977 h0
  · exact exists_978 h0
  · exact exists_979 h0
  · exact exists_980 h0
  · exact exists_981 h0
  · exact exists_982 h0
  · exact exists_983 h0
  · exact exists_984 h0
  · exact exists_985 h0
  · exact exists_986 h0
  · exact exists_987 h0
  · exact exists_988 h0
  · exact exists_989 h0
  · exact exists_990 h0
  · exact exists_991 h0
  · exact exists_992 h0
  · exact exists_993 h0
  · exact exists_994 h0
  · exact exists_995 h0
  · exact exists_996 h0
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0

private theorem of_range (n : ℕ) (hlo : 851 ≤ n) (hN : n ≤ 1000) (h0 : n % 27 = 10) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 876 with h876 | h876
  · exact block_851_875 n hlo (Nat.lt_succ_iff.mp h876) h0
  rcases Nat.lt_or_ge n 901 with h901 | h901
  · exact block_876_900 n h876 (Nat.lt_succ_iff.mp h901) h0
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n h901 (Nat.lt_succ_iff.mp h926) h0
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0
  exact block_976_1000 n h976 hN h0

def H1 : Prop := ∀ n : ℕ, 850 < n → n ≤ 1000 → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1000 < n → n % 27 = 10 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 851 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

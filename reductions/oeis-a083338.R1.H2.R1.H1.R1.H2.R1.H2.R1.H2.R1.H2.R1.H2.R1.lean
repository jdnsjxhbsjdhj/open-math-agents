import OMAReductions.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083338.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1050 (cases in [901, 1050]). -/

namespace OMA.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_901 (hm : 901 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 901 :=
  ⟨3, 11, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_902 (hm : 902 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 902 :=
  by omega
private theorem exists_903 (hm : 903 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 903 :=
  by omega
private theorem exists_904 (hm : 904 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 904 :=
  by omega
private theorem exists_905 (hm : 905 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 905 :=
  ⟨3, 19, 883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 (hm : 906 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 906 :=
  by omega
private theorem exists_907 (hm : 907 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 907 :=
  by omega
private theorem exists_908 (hm : 908 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 908 :=
  by omega
private theorem exists_909 (hm : 909 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 909 :=
  ⟨3, 19, 887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 (hm : 910 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 910 :=
  by omega
private theorem exists_911 (hm : 911 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 911 :=
  by omega
private theorem exists_912 (hm : 912 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 912 :=
  by omega
private theorem exists_913 (hm : 913 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 913 :=
  ⟨3, 3, 907, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 (hm : 914 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 914 :=
  by omega
private theorem exists_915 (hm : 915 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 915 :=
  by omega
private theorem exists_916 (hm : 916 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 916 :=
  by omega
private theorem exists_917 (hm : 917 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 917 :=
  ⟨3, 3, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 (hm : 918 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 918 :=
  by omega
private theorem exists_919 (hm : 919 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 919 :=
  by omega
private theorem exists_920 (hm : 920 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 920 :=
  by omega
private theorem exists_921 (hm : 921 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 921 :=
  ⟨3, 7, 911, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 (hm : 922 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 922 :=
  by omega
private theorem exists_923 (hm : 923 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 923 :=
  by omega
private theorem exists_924 (hm : 924 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 924 :=
  by omega
private theorem exists_925 (hm : 925 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 925 :=
  ⟨3, 3, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hm : 926 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 926 :=
  by omega
private theorem exists_927 (hm : 927 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 927 :=
  by omega
private theorem exists_928 (hm : 928 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 928 :=
  by omega
private theorem exists_929 (hm : 929 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 929 :=
  ⟨3, 7, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hm : 930 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 930 :=
  by omega
private theorem exists_931 (hm : 931 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 931 :=
  by omega
private theorem exists_932 (hm : 932 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 932 :=
  by omega
private theorem exists_933 (hm : 933 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 933 :=
  ⟨2, 2, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hm : 934 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 934 :=
  by omega
private theorem exists_935 (hm : 935 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 935 :=
  by omega
private theorem exists_936 (hm : 936 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 936 :=
  by omega
private theorem exists_937 (hm : 937 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 937 :=
  ⟨3, 5, 929, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hm : 938 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 938 :=
  by omega
private theorem exists_939 (hm : 939 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 939 :=
  by omega
private theorem exists_940 (hm : 940 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 940 :=
  by omega
private theorem exists_941 (hm : 941 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 941 :=
  ⟨2, 2, 937, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hm : 942 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 942 :=
  by omega
private theorem exists_943 (hm : 943 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 943 :=
  by omega
private theorem exists_944 (hm : 944 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 944 :=
  by omega
private theorem exists_945 (hm : 945 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 945 :=
  ⟨2, 2, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hm : 946 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 946 :=
  by omega
private theorem exists_947 (hm : 947 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 947 :=
  by omega
private theorem exists_948 (hm : 948 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 948 :=
  by omega
private theorem exists_949 (hm : 949 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 949 :=
  ⟨3, 5, 941, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hm : 950 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 950 :=
  by omega
private theorem exists_951 (hm : 951 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 951 :=
  by omega
private theorem exists_952 (hm : 952 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 952 :=
  by omega
private theorem exists_953 (hm : 953 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 953 :=
  ⟨3, 3, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hm : 954 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 954 :=
  by omega
private theorem exists_955 (hm : 955 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 955 :=
  by omega
private theorem exists_956 (hm : 956 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 956 :=
  by omega
private theorem exists_957 (hm : 957 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 957 :=
  ⟨2, 2, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hm : 958 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 958 :=
  by omega
private theorem exists_959 (hm : 959 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 959 :=
  by omega
private theorem exists_960 (hm : 960 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 960 :=
  by omega
private theorem exists_961 (hm : 961 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 961 :=
  ⟨3, 5, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hm : 962 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 962 :=
  by omega
private theorem exists_963 (hm : 963 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 963 :=
  by omega
private theorem exists_964 (hm : 964 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 964 :=
  by omega
private theorem exists_965 (hm : 965 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 965 :=
  ⟨3, 43, 919, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hm : 966 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 966 :=
  by omega
private theorem exists_967 (hm : 967 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 967 :=
  by omega
private theorem exists_968 (hm : 968 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 968 :=
  by omega
private theorem exists_969 (hm : 969 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 969 :=
  ⟨3, 13, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hm : 970 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 970 :=
  by omega
private theorem exists_971 (hm : 971 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 971 :=
  by omega
private theorem exists_972 (hm : 972 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 972 :=
  by omega
private theorem exists_973 (hm : 973 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 973 :=
  ⟨3, 3, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hm : 974 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 974 :=
  by omega
private theorem exists_975 (hm : 975 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 975 :=
  by omega
private theorem exists_976 (hm : 976 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 976 :=
  by omega
private theorem exists_977 (hm : 977 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 977 :=
  ⟨3, 3, 971, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hm : 978 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 978 :=
  by omega
private theorem exists_979 (hm : 979 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 979 :=
  by omega
private theorem exists_980 (hm : 980 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 980 :=
  by omega
private theorem exists_981 (hm : 981 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 981 :=
  ⟨2, 2, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hm : 982 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 982 :=
  by omega
private theorem exists_983 (hm : 983 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 983 :=
  by omega
private theorem exists_984 (hm : 984 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 984 :=
  by omega
private theorem exists_985 (hm : 985 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 985 :=
  ⟨3, 5, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hm : 986 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 986 :=
  by omega
private theorem exists_987 (hm : 987 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 987 :=
  by omega
private theorem exists_988 (hm : 988 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 988 :=
  by omega
private theorem exists_989 (hm : 989 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 989 :=
  ⟨3, 3, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hm : 990 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 990 :=
  by omega
private theorem exists_991 (hm : 991 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 991 :=
  by omega
private theorem exists_992 (hm : 992 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 992 :=
  by omega
private theorem exists_993 (hm : 993 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 993 :=
  ⟨3, 7, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hm : 994 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 994 :=
  by omega
private theorem exists_995 (hm : 995 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 995 :=
  by omega
private theorem exists_996 (hm : 996 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 996 :=
  by omega
private theorem exists_997 (hm : 997 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 997 :=
  ⟨3, 3, 991, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hm : 998 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 998 :=
  by omega
private theorem exists_999 (hm : 999 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 999 :=
  by omega
private theorem exists_1000 (hm : 1000 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1000 :=
  by omega
private theorem exists_1001 (hm : 1001 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1001 :=
  ⟨2, 2, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hm : 1002 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1002 :=
  by omega
private theorem exists_1003 (hm : 1003 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1003 :=
  by omega
private theorem exists_1004 (hm : 1004 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1004 :=
  by omega
private theorem exists_1005 (hm : 1005 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1005 :=
  ⟨3, 5, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hm : 1006 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1006 :=
  by omega
private theorem exists_1007 (hm : 1007 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1007 :=
  by omega
private theorem exists_1008 (hm : 1008 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1008 :=
  by omega
private theorem exists_1009 (hm : 1009 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1009 :=
  ⟨3, 23, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hm : 1010 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1010 :=
  by omega
private theorem exists_1011 (hm : 1011 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1011 :=
  by omega
private theorem exists_1012 (hm : 1012 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1012 :=
  by omega
private theorem exists_1013 (hm : 1013 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1013 :=
  ⟨2, 2, 1009, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hm : 1014 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1014 :=
  by omega
private theorem exists_1015 (hm : 1015 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1015 :=
  by omega
private theorem exists_1016 (hm : 1016 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1016 :=
  by omega
private theorem exists_1017 (hm : 1017 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1017 :=
  ⟨2, 2, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hm : 1018 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1018 :=
  by omega
private theorem exists_1019 (hm : 1019 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1019 :=
  by omega
private theorem exists_1020 (hm : 1020 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1020 :=
  by omega
private theorem exists_1021 (hm : 1021 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1021 :=
  ⟨3, 5, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hm : 1022 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1022 :=
  by omega
private theorem exists_1023 (hm : 1023 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1023 :=
  by omega
private theorem exists_1024 (hm : 1024 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1024 :=
  by omega
private theorem exists_1025 (hm : 1025 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1025 :=
  ⟨2, 2, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hm : 1026 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1026 :=
  by omega
private theorem exists_1027 (hm : 1027 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1027 :=
  by omega
private theorem exists_1028 (hm : 1028 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1028 :=
  by omega
private theorem exists_1029 (hm : 1029 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1029 :=
  ⟨3, 5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hm : 1030 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1030 :=
  by omega
private theorem exists_1031 (hm : 1031 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1031 :=
  by omega
private theorem exists_1032 (hm : 1032 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1032 :=
  by omega
private theorem exists_1033 (hm : 1033 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1033 :=
  ⟨3, 11, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hm : 1034 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1034 :=
  by omega
private theorem exists_1035 (hm : 1035 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1035 :=
  by omega
private theorem exists_1036 (hm : 1036 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1036 :=
  by omega
private theorem exists_1037 (hm : 1037 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1037 :=
  ⟨2, 2, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hm : 1038 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1038 :=
  by omega
private theorem exists_1039 (hm : 1039 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1039 :=
  by omega
private theorem exists_1040 (hm : 1040 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1040 :=
  by omega
private theorem exists_1041 (hm : 1041 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1041 :=
  ⟨3, 5, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hm : 1042 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1042 :=
  by omega
private theorem exists_1043 (hm : 1043 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1043 :=
  by omega
private theorem exists_1044 (hm : 1044 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1044 :=
  by omega
private theorem exists_1045 (hm : 1045 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1045 :=
  ⟨3, 3, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hm : 1046 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1046 :=
  by omega
private theorem exists_1047 (hm : 1047 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1047 :=
  by omega
private theorem exists_1048 (hm : 1048 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1048 :=
  by omega
private theorem exists_1049 (hm : 1049 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1049 :=
  ⟨3, 7, 1039, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hm : 1050 % 4 = 1) : ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 1050 :=
  by omega

private theorem block_901_925 (n : ℕ) (hlo : 901 ≤ n) (hhi : n ≤ 925) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_901 h1
  · exact exists_902 h1
  · exact exists_903 h1
  · exact exists_904 h1
  · exact exists_905 h1
  · exact exists_906 h1
  · exact exists_907 h1
  · exact exists_908 h1
  · exact exists_909 h1
  · exact exists_910 h1
  · exact exists_911 h1
  · exact exists_912 h1
  · exact exists_913 h1
  · exact exists_914 h1
  · exact exists_915 h1
  · exact exists_916 h1
  · exact exists_917 h1
  · exact exists_918 h1
  · exact exists_919 h1
  · exact exists_920 h1
  · exact exists_921 h1
  · exact exists_922 h1
  · exact exists_923 h1
  · exact exists_924 h1
  · exact exists_925 h1
private theorem block_926_950 (n : ℕ) (hlo : 926 ≤ n) (hhi : n ≤ 950) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_926 h1
  · exact exists_927 h1
  · exact exists_928 h1
  · exact exists_929 h1
  · exact exists_930 h1
  · exact exists_931 h1
  · exact exists_932 h1
  · exact exists_933 h1
  · exact exists_934 h1
  · exact exists_935 h1
  · exact exists_936 h1
  · exact exists_937 h1
  · exact exists_938 h1
  · exact exists_939 h1
  · exact exists_940 h1
  · exact exists_941 h1
  · exact exists_942 h1
  · exact exists_943 h1
  · exact exists_944 h1
  · exact exists_945 h1
  · exact exists_946 h1
  · exact exists_947 h1
  · exact exists_948 h1
  · exact exists_949 h1
  · exact exists_950 h1
private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_951 h1
  · exact exists_952 h1
  · exact exists_953 h1
  · exact exists_954 h1
  · exact exists_955 h1
  · exact exists_956 h1
  · exact exists_957 h1
  · exact exists_958 h1
  · exact exists_959 h1
  · exact exists_960 h1
  · exact exists_961 h1
  · exact exists_962 h1
  · exact exists_963 h1
  · exact exists_964 h1
  · exact exists_965 h1
  · exact exists_966 h1
  · exact exists_967 h1
  · exact exists_968 h1
  · exact exists_969 h1
  · exact exists_970 h1
  · exact exists_971 h1
  · exact exists_972 h1
  · exact exists_973 h1
  · exact exists_974 h1
  · exact exists_975 h1
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_976 h1
  · exact exists_977 h1
  · exact exists_978 h1
  · exact exists_979 h1
  · exact exists_980 h1
  · exact exists_981 h1
  · exact exists_982 h1
  · exact exists_983 h1
  · exact exists_984 h1
  · exact exists_985 h1
  · exact exists_986 h1
  · exact exists_987 h1
  · exact exists_988 h1
  · exact exists_989 h1
  · exact exists_990 h1
  · exact exists_991 h1
  · exact exists_992 h1
  · exact exists_993 h1
  · exact exists_994 h1
  · exact exists_995 h1
  · exact exists_996 h1
  · exact exists_997 h1
  · exact exists_998 h1
  · exact exists_999 h1
  · exact exists_1000 h1
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1001 h1
  · exact exists_1002 h1
  · exact exists_1003 h1
  · exact exists_1004 h1
  · exact exists_1005 h1
  · exact exists_1006 h1
  · exact exists_1007 h1
  · exact exists_1008 h1
  · exact exists_1009 h1
  · exact exists_1010 h1
  · exact exists_1011 h1
  · exact exists_1012 h1
  · exact exists_1013 h1
  · exact exists_1014 h1
  · exact exists_1015 h1
  · exact exists_1016 h1
  · exact exists_1017 h1
  · exact exists_1018 h1
  · exact exists_1019 h1
  · exact exists_1020 h1
  · exact exists_1021 h1
  · exact exists_1022 h1
  · exact exists_1023 h1
  · exact exists_1024 h1
  · exact exists_1025 h1
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  interval_cases n
  · exact exists_1026 h1
  · exact exists_1027 h1
  · exact exists_1028 h1
  · exact exists_1029 h1
  · exact exists_1030 h1
  · exact exists_1031 h1
  · exact exists_1032 h1
  · exact exists_1033 h1
  · exact exists_1034 h1
  · exact exists_1035 h1
  · exact exists_1036 h1
  · exact exists_1037 h1
  · exact exists_1038 h1
  · exact exists_1039 h1
  · exact exists_1040 h1
  · exact exists_1041 h1
  · exact exists_1042 h1
  · exact exists_1043 h1
  · exact exists_1044 h1
  · exact exists_1045 h1
  · exact exists_1046 h1
  · exact exists_1047 h1
  · exact exists_1048 h1
  · exact exists_1049 h1
  · exact exists_1050 h1

private theorem of_range (n : ℕ) (hlo : 901 ≤ n) (hN : n ≤ 1050) (h0 : Odd n) (h1 : n % 4 = 1) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  rcases Nat.lt_or_ge n 926 with h926 | h926
  · exact block_901_925 n hlo (Nat.lt_succ_iff.mp h926) h0 h1
  rcases Nat.lt_or_ge n 951 with h951 | h951
  · exact block_926_950 n h926 (Nat.lt_succ_iff.mp h951) h0 h1
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n h951 (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  exact block_1026_1050 n h1026 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 900 < n → n ≤ 1050 → Odd n → n % 4 = 1 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop := ∀ n : ℕ, 1050 < n → Odd n → n % 4 = 1 → ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 901 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1050
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a083338_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

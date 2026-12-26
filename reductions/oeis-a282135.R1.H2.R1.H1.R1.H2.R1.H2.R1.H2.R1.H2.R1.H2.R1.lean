import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1051 (cases in [902, 1051]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_902 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 902 :=
  ⟨2, 899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_903 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 903 :=
  ⟨3, 899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_904 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 904 :=
  ⟨1, 902, by norm_num, by norm_num, by norm_num⟩
private theorem exists_905 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 905 :=
  ⟨2, 902, by norm_num, by norm_num, by norm_num⟩
private theorem exists_906 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 906 :=
  ⟨3, 902, by norm_num, by norm_num, by norm_num⟩
private theorem exists_907 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 907 :=
  ⟨7, 899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_908 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 908 :=
  ⟨1, 906, by norm_num, by norm_num, by norm_num⟩
private theorem exists_909 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 909 :=
  ⟨2, 906, by norm_num, by norm_num, by norm_num⟩
private theorem exists_910 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 910 :=
  ⟨3, 906, by norm_num, by norm_num, by norm_num⟩
private theorem exists_911 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 911 :=
  ⟨11, 899, by norm_num, by norm_num, by norm_num⟩
private theorem exists_912 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 912 :=
  ⟨5, 906, by norm_num, by norm_num, by norm_num⟩
private theorem exists_913 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 913 :=
  ⟨1, 911, by norm_num, by norm_num, by norm_num⟩
private theorem exists_914 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 914 :=
  ⟨1, 912, by norm_num, by norm_num, by norm_num⟩
private theorem exists_915 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 915 :=
  ⟨1, 913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_916 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 916 :=
  ⟨2, 913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_917 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 917 :=
  ⟨3, 913, by norm_num, by norm_num, by norm_num⟩
private theorem exists_918 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 918 :=
  ⟨1, 916, by norm_num, by norm_num, by norm_num⟩
private theorem exists_919 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 919 :=
  ⟨1, 917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_920 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 920 :=
  ⟨2, 917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_921 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 921 :=
  ⟨1, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_922 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 922 :=
  ⟨2, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 923 :=
  ⟨1, 921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 924 :=
  ⟨2, 921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 925 :=
  ⟨3, 921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 926 :=
  ⟨6, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 927 :=
  ⟨5, 921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 928 :=
  ⟨6, 921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 929 :=
  ⟨7, 921, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 930 :=
  ⟨1, 928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 931 :=
  ⟨2, 928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 932 :=
  ⟨3, 928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 933 :=
  ⟨1, 931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 934 :=
  ⟨2, 931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 935 :=
  ⟨3, 931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 936 :=
  ⟨7, 928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 937 :=
  ⟨5, 931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 938 :=
  ⟨6, 931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 939 :=
  ⟨7, 931, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 940 :=
  ⟨11, 928, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 941 :=
  ⟨1, 939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 942 :=
  ⟨2, 939, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 943 :=
  ⟨1, 941, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 944 :=
  ⟨1, 942, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 945 :=
  ⟨2, 942, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 946 :=
  ⟨1, 944, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 947 :=
  ⟨2, 944, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 948 :=
  ⟨3, 944, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 949 :=
  ⟨6, 942, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 950 :=
  ⟨1, 948, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 951 :=
  ⟨2, 948, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 952 :=
  ⟨3, 948, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 953 :=
  ⟨1, 951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 954 :=
  ⟨1, 952, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 955 :=
  ⟨2, 952, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 956 :=
  ⟨3, 952, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 957 :=
  ⟨5, 951, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 958 :=
  ⟨1, 956, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 959 :=
  ⟨2, 956, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 960 :=
  ⟨3, 956, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 961 :=
  ⟨12, 948, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 962 :=
  ⟨5, 956, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 963 :=
  ⟨6, 956, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 964 :=
  ⟨7, 956, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 965 :=
  ⟨1, 963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 966 :=
  ⟨2, 963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 967 :=
  ⟨3, 963, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 968 :=
  ⟨1, 966, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 969 :=
  ⟨1, 967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 970 :=
  ⟨1, 968, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 971 :=
  ⟨2, 968, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 972 :=
  ⟨3, 968, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 973 :=
  ⟨5, 967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 974 :=
  ⟨5, 968, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 975 :=
  ⟨1, 973, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 976 :=
  ⟨1, 974, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 977 :=
  ⟨2, 974, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 978 :=
  ⟨1, 976, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 979 :=
  ⟨1, 977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 980 :=
  ⟨2, 977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 981 :=
  ⟨1, 979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 982 :=
  ⟨2, 979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 983 :=
  ⟨3, 979, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 984 :=
  ⟨1, 982, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 985 :=
  ⟨1, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 986 :=
  ⟨2, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 987 :=
  ⟨3, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 988 :=
  ⟨5, 982, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 989 :=
  ⟨1, 987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 990 :=
  ⟨2, 987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 991 :=
  ⟨1, 989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 992 :=
  ⟨2, 989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 993 :=
  ⟨3, 989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 994 :=
  ⟨6, 987, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 995 :=
  ⟨5, 989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 996 :=
  ⟨6, 989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 997 :=
  ⟨7, 989, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 998 :=
  ⟨1, 996, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 999 :=
  ⟨1, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1000 :=
  ⟨2, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1001 :=
  ⟨3, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1002 :=
  ⟨5, 996, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1003 :=
  ⟨1, 1001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1004 :=
  ⟨2, 1001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1005 :=
  ⟨3, 1001, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1006 :=
  ⟨1, 1004, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1007 :=
  ⟨2, 1004, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1008 :=
  ⟨3, 1004, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1009 :=
  ⟨1, 1007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1010 :=
  ⟨1, 1008, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1011 :=
  ⟨2, 1008, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1012 :=
  ⟨3, 1008, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1013 :=
  ⟨5, 1007, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1014 :=
  ⟨5, 1008, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1015 :=
  ⟨6, 1008, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1016 :=
  ⟨1, 1014, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1017 :=
  ⟨2, 1014, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1018 :=
  ⟨1, 1016, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1019 :=
  ⟨2, 1016, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1020 :=
  ⟨1, 1018, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1021 :=
  ⟨2, 1018, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1022 :=
  ⟨3, 1018, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1023 :=
  ⟨1, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1024 :=
  ⟨2, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1025 :=
  ⟨1, 1023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1026 :=
  ⟨2, 1023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1027 :=
  ⟨3, 1023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1028 :=
  ⟨6, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1029 :=
  ⟨5, 1023, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1030 :=
  ⟨1, 1028, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1031 :=
  ⟨2, 1028, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1032 :=
  ⟨3, 1028, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1033 :=
  ⟨11, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1034 :=
  ⟨1, 1032, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1035 :=
  ⟨1, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1036 :=
  ⟨2, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1037 :=
  ⟨3, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1038 :=
  ⟨1, 1036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1039 :=
  ⟨2, 1036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1040 :=
  ⟨3, 1036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1041 :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1042 :=
  ⟨5, 1036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1043 :=
  ⟨6, 1036, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1044 :=
  ⟨1, 1042, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1045 :=
  ⟨1, 1043, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1046 :=
  ⟨1, 1044, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1047 :=
  ⟨2, 1044, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1048 :=
  ⟨3, 1044, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1049 :=
  ⟨1, 1047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1050 :=
  ⟨2, 1047, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1051 :=
  ⟨1, 1049, by norm_num, by norm_num, by norm_num⟩

private theorem block_902_926 (k : ℕ) (hlo : 902 ≤ k) (hhi : k ≤ 926) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_912
  · exact exists_913
  · exact exists_914
  · exact exists_915
  · exact exists_916
  · exact exists_917
  · exact exists_918
  · exact exists_919
  · exact exists_920
  · exact exists_921
  · exact exists_922
  · exact exists_923
  · exact exists_924
  · exact exists_925
  · exact exists_926
private theorem block_927_951 (k : ℕ) (hlo : 927 ≤ k) (hhi : k ≤ 951) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_927
  · exact exists_928
  · exact exists_929
  · exact exists_930
  · exact exists_931
  · exact exists_932
  · exact exists_933
  · exact exists_934
  · exact exists_935
  · exact exists_936
  · exact exists_937
  · exact exists_938
  · exact exists_939
  · exact exists_940
  · exact exists_941
  · exact exists_942
  · exact exists_943
  · exact exists_944
  · exact exists_945
  · exact exists_946
  · exact exists_947
  · exact exists_948
  · exact exists_949
  · exact exists_950
  · exact exists_951
private theorem block_952_976 (k : ℕ) (hlo : 952 ≤ k) (hhi : k ≤ 976) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_952
  · exact exists_953
  · exact exists_954
  · exact exists_955
  · exact exists_956
  · exact exists_957
  · exact exists_958
  · exact exists_959
  · exact exists_960
  · exact exists_961
  · exact exists_962
  · exact exists_963
  · exact exists_964
  · exact exists_965
  · exact exists_966
  · exact exists_967
  · exact exists_968
  · exact exists_969
  · exact exists_970
  · exact exists_971
  · exact exists_972
  · exact exists_973
  · exact exists_974
  · exact exists_975
  · exact exists_976
private theorem block_977_1001 (k : ℕ) (hlo : 977 ≤ k) (hhi : k ≤ 1001) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_977
  · exact exists_978
  · exact exists_979
  · exact exists_980
  · exact exists_981
  · exact exists_982
  · exact exists_983
  · exact exists_984
  · exact exists_985
  · exact exists_986
  · exact exists_987
  · exact exists_988
  · exact exists_989
  · exact exists_990
  · exact exists_991
  · exact exists_992
  · exact exists_993
  · exact exists_994
  · exact exists_995
  · exact exists_996
  · exact exists_997
  · exact exists_998
  · exact exists_999
  · exact exists_1000
  · exact exists_1001
private theorem block_1002_1026 (k : ℕ) (hlo : 1002 ≤ k) (hhi : k ≤ 1026) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_1002
  · exact exists_1003
  · exact exists_1004
  · exact exists_1005
  · exact exists_1006
  · exact exists_1007
  · exact exists_1008
  · exact exists_1009
  · exact exists_1010
  · exact exists_1011
  · exact exists_1012
  · exact exists_1013
  · exact exists_1014
  · exact exists_1015
  · exact exists_1016
  · exact exists_1017
  · exact exists_1018
  · exact exists_1019
  · exact exists_1020
  · exact exists_1021
  · exact exists_1022
  · exact exists_1023
  · exact exists_1024
  · exact exists_1025
  · exact exists_1026
private theorem block_1027_1051 (k : ℕ) (hlo : 1027 ≤ k) (hhi : k ≤ 1051) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_1027
  · exact exists_1028
  · exact exists_1029
  · exact exists_1030
  · exact exists_1031
  · exact exists_1032
  · exact exists_1033
  · exact exists_1034
  · exact exists_1035
  · exact exists_1036
  · exact exists_1037
  · exact exists_1038
  · exact exists_1039
  · exact exists_1040
  · exact exists_1041
  · exact exists_1042
  · exact exists_1043
  · exact exists_1044
  · exact exists_1045
  · exact exists_1046
  · exact exists_1047
  · exact exists_1048
  · exact exists_1049
  · exact exists_1050
  · exact exists_1051

private theorem of_range (k : ℕ) (hlo : 902 ≤ k) (hN : k ≤ 1051) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 927 with h927 | h927
  · exact block_902_926 k hlo (Nat.lt_succ_iff.mp h927)
  rcases Nat.lt_or_ge k 952 with h952 | h952
  · exact block_927_951 k h927 (Nat.lt_succ_iff.mp h952)
  rcases Nat.lt_or_ge k 977 with h977 | h977
  · exact block_952_976 k h952 (Nat.lt_succ_iff.mp h977)
  rcases Nat.lt_or_ge k 1002 with h1002 | h1002
  · exact block_977_1001 k h977 (Nat.lt_succ_iff.mp h1002)
  rcases Nat.lt_or_ge k 1027 with h1027 | h1027
  · exact block_1002_1026 k h1002 (Nat.lt_succ_iff.mp h1027)
  exact block_1027_1051 k h1027 hN

def H1 : Prop := ∀ k : ℕ, 901 < k → k ≤ 1051 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 1051 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 902 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1051
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

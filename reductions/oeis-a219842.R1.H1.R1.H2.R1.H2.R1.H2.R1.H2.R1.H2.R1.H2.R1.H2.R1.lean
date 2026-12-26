import OMAReductions.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219842.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1071 (cases in [922, 1071]). -/

namespace OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_922 (hup : 922 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 922 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 916, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_923 (hup : 923 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 923 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 920, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_924 (hup : 924 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 924 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 923, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_925 (hup : 925 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 925 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 921, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_926 (hup : 926 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 926 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 924, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_927 (hup : 927 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 927 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 925, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_928 (hup : 928 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 928 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 924, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_929 (hup : 929 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 929 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_930 (hup : 930 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 930 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 927, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_931 (hup : 931 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 931 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_932 (hup : 932 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 932 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 926, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_933 (hup : 933 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 933 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 930, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_934 (hup : 934 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 934 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_935 (hup : 935 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 935 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_936 (hup : 936 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 936 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 935, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_937 (hup : 937 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 937 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 936, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_938 (hup : 938 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 938 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨14, 924, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_939 (hup : 939 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 939 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 938, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_940 (hup : 940 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 940 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 939, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_941 (hup : 941 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 941 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 933, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_942 (hup : 942 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 942 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 940, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_943 (hup : 943 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 943 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 940, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_944 (hup : 944 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 944 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 942, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_945 (hup : 945 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 945 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 944, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_946 (hup : 946 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 946 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_947 (hup : 947 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 947 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 942, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_948 (hup : 948 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 948 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 943, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_949 (hup : 949 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 949 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 945, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_950 (hup : 950 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 950 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_951 (hup : 951 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 951 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hup : 952 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 952 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 946, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hup : 953 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 953 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hup : 954 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 954 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 953, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hup : 955 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 955 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 946, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (hup : 956 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 956 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hup : 957 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 957 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 956, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (hup : 958 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 958 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨13, 945, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hup : 959 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 959 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 956, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hup : 960 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 960 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (hup : 961 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 961 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 958, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hup : 962 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 962 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 947, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hup : 963 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 963 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 959, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hup : 964 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 964 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 960, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hup : 965 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 965 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hup : 966 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 966 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hup : 967 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 967 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 966, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hup : 968 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 968 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 965, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hup : 969 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 969 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 962, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (hup : 970 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 970 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨9, 961, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hup : 971 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 971 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 969, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hup : 972 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 972 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (hup : 973 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 973 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hup : 974 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 974 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 972, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hup : 975 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 975 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 974, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (hup : 976 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 976 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hup : 977 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 977 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 972, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (hup : 978 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 978 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 975, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hup : 979 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 979 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 976, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (hup : 980 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 980 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 974, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hup : 981 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 981 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hup : 982 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 982 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨10, 972, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hup : 983 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 983 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 980, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hup : 984 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 984 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 982, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hup : 985 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 985 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 978, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hup : 986 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 986 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 981, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hup : 987 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 987 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 986, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hup : 988 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 988 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 984, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hup : 989 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 989 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 978, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hup : 990 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 990 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hup : 991 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 991 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 985, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (hup : 992 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 992 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hup : 993 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 993 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 985, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hup : 994 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 994 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hup : 995 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 995 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 992, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hup : 996 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 996 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 992, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hup : 997 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 997 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 996, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hup : 998 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 998 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 993, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hup : 999 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 999 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 998, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hup : 1000 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1000 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hup : 1001 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1001 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 995, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hup : 1002 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1002 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hup : 1003 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1003 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 999, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hup : 1004 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1004 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hup : 1005 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1005 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1003, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (hup : 1006 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1006 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1005, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hup : 1007 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1007 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1005, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hup : 1008 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1008 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1000, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (hup : 1009 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1009 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1008, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hup : 1010 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1010 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hup : 1011 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1011 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1006, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (hup : 1012 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1012 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1006, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hup : 1013 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1013 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨23, 990, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hup : 1014 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1014 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1013, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (hup : 1015 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1015 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hup : 1016 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1016 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hup : 1017 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1017 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨11, 1006, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hup : 1018 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1018 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1015, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hup : 1019 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1019 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hup : 1020 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1020 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1019, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hup : 1021 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1021 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (hup : 1022 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1022 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨15, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hup : 1023 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1023 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hup : 1024 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1024 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (hup : 1025 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1025 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hup : 1026 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1026 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (hup : 1027 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1027 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1026, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hup : 1028 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1028 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hup : 1029 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1029 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hup : 1030 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1030 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1027, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hup : 1031 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1031 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1025, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hup : 1032 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1032 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1031, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (hup : 1033 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1033 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1029, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hup : 1034 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1034 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1032, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hup : 1035 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1035 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1034, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (hup : 1036 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1036 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hup : 1037 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1037 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1032, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (hup : 1038 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1038 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1035, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hup : 1039 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1039 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1036, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hup : 1040 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1040 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1038, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hup : 1041 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1041 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1040, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hup : 1042 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1042 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1041, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hup : 1043 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1043 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨8, 1035, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hup : 1044 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1044 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (hup : 1045 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1045 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1044, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (hup : 1046 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1046 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1044, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hup : 1047 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1047 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨7, 1040, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hup : 1048 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1048 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1045, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hup : 1049 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1049 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1046, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hup : 1050 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1050 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (hup : 1051 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1051 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hup : 1052 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1052 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hup : 1053 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1053 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (hup : 1054 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1054 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨6, 1048, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hup : 1055 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1055 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hup : 1056 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1056 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1055, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (hup : 1057 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1057 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1056, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hup : 1058 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1058 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨5, 1053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hup : 1059 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1059 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1057, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (hup : 1060 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1060 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1057, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hup : 1061 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1061 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨18, 1043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (hup : 1062 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1062 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1060, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (hup : 1063 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1063 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1060, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hup : 1064 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1064 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨3, 1061, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hup : 1065 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1065 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (hup : 1066 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1066 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1065, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hup : 1067 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1067 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1065, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hup : 1068 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1068 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨4, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hup : 1069 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1069 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1068, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (hup : 1070 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1070 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨2, 1068, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hup : 1071 ≤ 100000000) : ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ 1071 = x + y ∧ (2 * x * y + 1).Prime :=
  ⟨1, 1070, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_922_946 (n : ℕ) (hlo : 922 ≤ n) (hhi : n ≤ 946) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_922 h0
  · exact exists_923 h0
  · exact exists_924 h0
  · exact exists_925 h0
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
private theorem block_947_971 (n : ℕ) (hlo : 947 ≤ n) (hhi : n ≤ 971) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_947 h0
  · exact exists_948 h0
  · exact exists_949 h0
  · exact exists_950 h0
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
private theorem block_972_996 (n : ℕ) (hlo : 972 ≤ n) (hhi : n ≤ 996) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_972 h0
  · exact exists_973 h0
  · exact exists_974 h0
  · exact exists_975 h0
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
private theorem block_997_1021 (n : ℕ) (hlo : 997 ≤ n) (hhi : n ≤ 1021) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_997 h0
  · exact exists_998 h0
  · exact exists_999 h0
  · exact exists_1000 h0
  · exact exists_1001 h0
  · exact exists_1002 h0
  · exact exists_1003 h0
  · exact exists_1004 h0
  · exact exists_1005 h0
  · exact exists_1006 h0
  · exact exists_1007 h0
  · exact exists_1008 h0
  · exact exists_1009 h0
  · exact exists_1010 h0
  · exact exists_1011 h0
  · exact exists_1012 h0
  · exact exists_1013 h0
  · exact exists_1014 h0
  · exact exists_1015 h0
  · exact exists_1016 h0
  · exact exists_1017 h0
  · exact exists_1018 h0
  · exact exists_1019 h0
  · exact exists_1020 h0
  · exact exists_1021 h0
private theorem block_1022_1046 (n : ℕ) (hlo : 1022 ≤ n) (hhi : n ≤ 1046) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
  · exact exists_1026 h0
  · exact exists_1027 h0
  · exact exists_1028 h0
  · exact exists_1029 h0
  · exact exists_1030 h0
  · exact exists_1031 h0
  · exact exists_1032 h0
  · exact exists_1033 h0
  · exact exists_1034 h0
  · exact exists_1035 h0
  · exact exists_1036 h0
  · exact exists_1037 h0
  · exact exists_1038 h0
  · exact exists_1039 h0
  · exact exists_1040 h0
  · exact exists_1041 h0
  · exact exists_1042 h0
  · exact exists_1043 h0
  · exact exists_1044 h0
  · exact exists_1045 h0
  · exact exists_1046 h0
private theorem block_1047_1071 (n : ℕ) (hlo : 1047 ≤ n) (hhi : n ≤ 1071) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  interval_cases n
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
  · exact exists_1051 h0
  · exact exists_1052 h0
  · exact exists_1053 h0
  · exact exists_1054 h0
  · exact exists_1055 h0
  · exact exists_1056 h0
  · exact exists_1057 h0
  · exact exists_1058 h0
  · exact exists_1059 h0
  · exact exists_1060 h0
  · exact exists_1061 h0
  · exact exists_1062 h0
  · exact exists_1063 h0
  · exact exists_1064 h0
  · exact exists_1065 h0
  · exact exists_1066 h0
  · exact exists_1067 h0
  · exact exists_1068 h0
  · exact exists_1069 h0
  · exact exists_1070 h0
  · exact exists_1071 h0

private theorem of_range (n : ℕ) (hlo : 922 ≤ n) (hN : n ≤ 1071) (h0 : n ≤ 100000000) :
    ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime := by
  rcases Nat.lt_or_ge n 947 with h947 | h947
  · exact block_922_946 n hlo (Nat.lt_succ_iff.mp h947) h0
  rcases Nat.lt_or_ge n 972 with h972 | h972
  · exact block_947_971 n h947 (Nat.lt_succ_iff.mp h972) h0
  rcases Nat.lt_or_ge n 997 with h997 | h997
  · exact block_972_996 n h972 (Nat.lt_succ_iff.mp h997) h0
  rcases Nat.lt_or_ge n 1022 with h1022 | h1022
  · exact block_997_1021 n h997 (Nat.lt_succ_iff.mp h1022) h0
  rcases Nat.lt_or_ge n 1047 with h1047 | h1047
  · exact block_1022_1046 n h1022 (Nat.lt_succ_iff.mp h1047) h0
  exact block_1047_1071 n h1047 hN h0

def H1 : Prop := ∀ n : ℕ, 921 < n → n ≤ 1071 → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1071 < n → n ≤ 100000000 → ∃ x y : ℕ, 0 < x ∧ x ≤ y ∧ n = x + y ∧ (2 * x * y + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 922 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1071
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a219842_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

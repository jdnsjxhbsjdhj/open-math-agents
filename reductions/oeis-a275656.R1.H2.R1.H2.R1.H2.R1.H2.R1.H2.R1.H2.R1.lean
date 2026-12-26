import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (h0 : 0 < 951) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 951 :=
  ⟨0, 1, 7, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (h0 : 0 < 952) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 952 :=
  ⟨1, 2, 8, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (h0 : 0 < 953) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 953 :=
  ⟨0, 4, 6, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (h0 : 0 < 954) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 954 :=
  ⟨0, 0, 13, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (h0 : 0 < 955) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 955 :=
  ⟨0, 0, 15, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_956 (h0 : 0 < 956) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 956 :=
  ⟨0, 1, 15, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (h0 : 0 < 957) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 957 :=
  ⟨1, 1, 9, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_958 (h0 : 0 < 958) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 958 :=
  ⟨0, 2, 13, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (h0 : 0 < 959) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 959 :=
  ⟨0, 2, 15, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (h0 : 0 < 960) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 960 :=
  ⟨2, 1, 3, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (h0 : 0 < 961) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 961 :=
  ⟨1, 2, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (h0 : 0 < 962) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 962 :=
  ⟨0, 0, 0, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (h0 : 0 < 963) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 963 :=
  ⟨0, 0, 1, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (h0 : 0 < 964) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 964 :=
  ⟨0, 1, 1, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (h0 : 0 < 965) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 965 :=
  ⟨0, 0, 8, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (h0 : 0 < 966) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 966 :=
  ⟨0, 0, 2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (h0 : 0 < 967) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 967 :=
  ⟨0, 1, 2, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (h0 : 0 < 968) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 968 :=
  ⟨1, 0, 4, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (h0 : 0 < 969) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 969 :=
  ⟨0, 0, 22, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_970 (h0 : 0 < 970) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 970 :=
  ⟨0, 1, 22, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (h0 : 0 < 971) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 971 :=
  ⟨0, 0, 3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (h0 : 0 < 972) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 972 :=
  ⟨0, 1, 3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (h0 : 0 < 973) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 973 :=
  ⟨0, 2, 22, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (h0 : 0 < 974) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 974 :=
  ⟨0, 3, 8, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (h0 : 0 < 975) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 975 :=
  ⟨0, 2, 3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_976 (h0 : 0 < 976) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 976 :=
  ⟨1, 1, 11, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (h0 : 0 < 977) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 977 :=
  ⟨0, 0, 20, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_978 (h0 : 0 < 978) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 978 :=
  ⟨0, 0, 4, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (h0 : 0 < 979) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 979 :=
  ⟨0, 1, 4, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_980 (h0 : 0 < 980) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 980 :=
  ⟨0, 3, 3, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (h0 : 0 < 981) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 981 :=
  ⟨0, 0, 14, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (h0 : 0 < 982) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 982 :=
  ⟨0, 0, 9, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (h0 : 0 < 983) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 983 :=
  ⟨0, 1, 9, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (h0 : 0 < 984) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 984 :=
  ⟨1, 0, 7, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (h0 : 0 < 985) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 985 :=
  ⟨0, 2, 14, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (h0 : 0 < 986) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 986 :=
  ⟨0, 0, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (h0 : 0 < 987) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 987 :=
  ⟨0, 0, 5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (h0 : 0 < 988) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 988 :=
  ⟨0, 1, 5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (h0 : 0 < 989) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 989 :=
  ⟨1, 0, 6, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (h0 : 0 < 990) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 990 :=
  ⟨0, 2, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (h0 : 0 < 991) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 991 :=
  ⟨0, 2, 5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_992 (h0 : 0 < 992) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 992 :=
  ⟨2, 0, 5, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (h0 : 0 < 993) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 993 :=
  ⟨0, 4, 20, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (h0 : 0 < 994) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 994 :=
  ⟨0, 4, 4, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (h0 : 0 < 995) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 995 :=
  ⟨0, 3, 12, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (h0 : 0 < 996) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 996 :=
  ⟨0, 3, 5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (h0 : 0 < 997) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 997 :=
  ⟨0, 4, 14, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (h0 : 0 < 998) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 998 :=
  ⟨0, 0, 6, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (h0 : 0 < 999) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 999 :=
  ⟨0, 1, 6, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (h0 : 0 < 1000) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1000 :=
  ⟨1, 2, 7, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (h0 : 0 < 1001) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1001 :=
  ⟨0, 0, 10, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (h0 : 0 < 1002) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1002 :=
  ⟨0, 1, 10, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (h0 : 0 < 1003) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1003 :=
  ⟨0, 4, 5, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (h0 : 0 < 1004) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1004 :=
  ⟨0, 7, 15, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (h0 : 0 < 1005) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1005 :=
  ⟨0, 2, 10, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1006 (h0 : 0 < 1006) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1006 :=
  ⟨0, 5, 14, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (h0 : 0 < 1007) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1007 :=
  ⟨0, 3, 6, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (h0 : 0 < 1008) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1008 :=
  ⟨1, 1, 5, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (h0 : 0 < 1009) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1009 :=
  ⟨1, 4, 5, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (h0 : 0 < 1010) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1010 :=
  ⟨0, 0, 15, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (h0 : 0 < 1011) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1011 :=
  ⟨0, 0, 7, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1012 (h0 : 0 < 1012) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1012 :=
  ⟨0, 1, 7, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (h0 : 0 < 1013) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1013 :=
  ⟨0, 6, 20, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (h0 : 0 < 1014) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1014 :=
  ⟨0, 0, 22, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1015 (h0 : 0 < 1015) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1015 :=
  ⟨0, 1, 22, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (h0 : 0 < 1016) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1016 :=
  ⟨1, 3, 10, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (h0 : 0 < 1017) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1017 :=
  ⟨0, 4, 10, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (h0 : 0 < 1018) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1018 :=
  ⟨0, 0, 21, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (h0 : 0 < 1019) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1019 :=
  ⟨0, 0, 17, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (h0 : 0 < 1020) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1020 :=
  ⟨0, 1, 17, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (h0 : 0 < 1021) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1021 :=
  ⟨1, 0, 12, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1022 (h0 : 0 < 1022) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1022 :=
  ⟨0, 0, 11, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (h0 : 0 < 1023) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1023 :=
  ⟨0, 1, 11, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (h0 : 0 < 1024) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1024 :=
  ⟨4, 1, 1, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (h0 : 0 < 1025) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1025 :=
  ⟨0, 0, 0, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (h0 : 0 < 1026) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1026 :=
  ⟨0, 0, 1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (h0 : 0 < 1027) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1027 :=
  ⟨0, 1, 1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (h0 : 0 < 1028) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1028 :=
  ⟨0, 3, 17, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (h0 : 0 < 1029) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1029 :=
  ⟨0, 0, 2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (h0 : 0 < 1030) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1030 :=
  ⟨0, 1, 2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (h0 : 0 < 1031) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1031 :=
  ⟨0, 3, 11, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (h0 : 0 < 1032) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1032 :=
  ⟨1, 0, 1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (h0 : 0 < 1033) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1033 :=
  ⟨0, 2, 2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (h0 : 0 < 1034) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1034 :=
  ⟨0, 0, 3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (h0 : 0 < 1035) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1035 :=
  ⟨0, 1, 3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1036 (h0 : 0 < 1036) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1036 :=
  ⟨0, 5, 7, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (h0 : 0 < 1037) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1037 :=
  ⟨0, 6, 10, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1038 (h0 : 0 < 1038) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1038 :=
  ⟨0, 0, 14, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (h0 : 0 < 1039) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1039 :=
  ⟨0, 1, 14, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (h0 : 0 < 1040) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1040 :=
  ⟨1, 3, 5, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (h0 : 0 < 1041) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1041 :=
  ⟨0, 0, 4, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (h0 : 0 < 1042) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1042 :=
  ⟨0, 1, 4, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (h0 : 0 < 1043) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1043 :=
  ⟨0, 0, 9, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (h0 : 0 < 1044) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1044 :=
  ⟨0, 1, 9, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1045 (h0 : 0 < 1045) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1045 :=
  ⟨0, 0, 12, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1046 (h0 : 0 < 1046) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1046 :=
  ⟨0, 1, 12, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (h0 : 0 < 1047) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1047 :=
  ⟨0, 2, 9, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (h0 : 0 < 1048) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1048 :=
  ⟨1, 0, 6, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (h0 : 0 < 1049) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1049 :=
  ⟨0, 2, 12, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (h0 : 0 < 1050) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1050 :=
  ⟨0, 0, 5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (h0 : 0 < 1051) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1051 :=
  ⟨0, 1, 5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (h0 : 0 < 1052) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1052 :=
  ⟨0, 3, 9, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (h0 : 0 < 1053) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1053 :=
  ⟨1, 3, 11, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (h0 : 0 < 1054) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1054 :=
  ⟨0, 0, 18, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (h0 : 0 < 1055) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1055 :=
  ⟨0, 1, 18, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (h0 : 0 < 1056) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1056 :=
  ⟨2, 0, 1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1057 (h0 : 0 < 1057) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1057 :=
  ⟨0, 4, 4, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (h0 : 0 < 1058) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1058 :=
  ⟨0, 2, 18, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (h0 : 0 < 1059) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1059 :=
  ⟨0, 0, 23, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1060 (h0 : 0 < 1060) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1060 :=
  ⟨0, 1, 23, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (h0 : 0 < 1061) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1061 :=
  ⟨0, 0, 6, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1062 (h0 : 0 < 1062) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1062 :=
  ⟨0, 0, 10, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (h0 : 0 < 1063) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1063 :=
  ⟨0, 1, 10, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (h0 : 0 < 1064) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1064 :=
  ⟨1, 0, 3, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (h0 : 0 < 1065) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1065 :=
  ⟨0, 2, 6, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1066 (h0 : 0 < 1066) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1066 :=
  ⟨0, 2, 10, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (h0 : 0 < 1067) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1067 :=
  ⟨0, 0, 15, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (h0 : 0 < 1068) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1068 :=
  ⟨0, 1, 15, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (h0 : 0 < 1069) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1069 :=
  ⟨0, 10, 22, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1070 (h0 : 0 < 1070) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1070 :=
  ⟨0, 0, 13, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (h0 : 0 < 1071) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1071 :=
  ⟨0, 1, 13, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (h0 : 0 < 1072) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1072 :=
  ⟨1, 5, 11, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (h0 : 0 < 1073) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1073 :=
  ⟨0, 12, 12, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (h0 : 0 < 1074) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1074 :=
  ⟨0, 0, 7, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (h0 : 0 < 1075) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1075 :=
  ⟨0, 1, 7, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (h0 : 0 < 1076) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1076 :=
  ⟨0, 3, 15, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (h0 : 0 < 1077) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1077 :=
  ⟨0, 0, 20, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 (h0 : 0 < 1078) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1078 :=
  ⟨0, 1, 20, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (h0 : 0 < 1079) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1079 :=
  ⟨0, 3, 13, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 (h0 : 0 < 1080) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1080 :=
  ⟨1, 0, 10, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (h0 : 0 < 1081) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1081 :=
  ⟨0, 2, 20, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (h0 : 0 < 1082) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1082 :=
  ⟨0, 8, 21, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (h0 : 0 < 1083) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1083 :=
  ⟨0, 0, 11, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (h0 : 0 < 1084) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1084 :=
  ⟨0, 1, 11, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (h0 : 0 < 1085) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1085 :=
  ⟨1, 4, 12, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (h0 : 0 < 1086) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1086 :=
  ⟨0, 3, 20, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (h0 : 0 < 1087) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1087 :=
  ⟨0, 2, 11, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 (h0 : 0 < 1088) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1088 :=
  ⟨2, 3, 3, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (h0 : 0 < 1089) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1089 :=
  ⟨0, 0, 8, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (h0 : 0 < 1090) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1090 :=
  ⟨0, 0, 0, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (h0 : 0 < 1091) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1091 :=
  ⟨0, 0, 1, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 (h0 : 0 < 1092) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1092 :=
  ⟨0, 1, 1, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (h0 : 0 < 1093) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1093 :=
  ⟨0, 2, 8, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (h0 : 0 < 1094) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1094 :=
  ⟨0, 0, 2, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (h0 : 0 < 1095) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1095 :=
  ⟨0, 1, 2, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 (h0 : 0 < 1096) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1096 :=
  ⟨1, 1, 4, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (h0 : 0 < 1097) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1097 :=
  ⟨0, 0, 14, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (h0 : 0 < 1098) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1098 :=
  ⟨0, 0, 16, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (h0 : 0 < 1099) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1099 :=
  ⟨0, 0, 3, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (h0 : 0 < 1100) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1100 :=
  ⟨0, 1, 3, 33, by norm_num, by norm_num, by norm_num⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_1022 h0
  · exact exists_1023 h0
  · exact exists_1024 h0
  · exact exists_1025 h0
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_1047 h0
  · exact exists_1048 h0
  · exact exists_1049 h0
  · exact exists_1050 h0
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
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
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1076 h0
  · exact exists_1077 h0
  · exact exists_1078 h0
  · exact exists_1079 h0
  · exact exists_1080 h0
  · exact exists_1081 h0
  · exact exists_1082 h0
  · exact exists_1083 h0
  · exact exists_1084 h0
  · exact exists_1085 h0
  · exact exists_1086 h0
  · exact exists_1087 h0
  · exact exists_1088 h0
  · exact exists_1089 h0
  · exact exists_1090 h0
  · exact exists_1091 h0
  · exact exists_1092 h0
  · exact exists_1093 h0
  · exact exists_1094 h0
  · exact exists_1095 h0
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0
  exact block_1076_1100 n h1076 hN h0

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1100 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

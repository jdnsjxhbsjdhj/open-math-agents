import OMAReductions.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a111252.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (hm : 951 % 3 = 2) (hp : (2 * 951 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 951 ^ 2 < p ∧ p < (951 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_952 (hm : 952 % 3 = 2) (hp : (2 * 952 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 952 ^ 2 < p ∧ p < (952 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_953 (hm : 953 % 3 = 2) (hp : (2 * 953 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 953 ^ 2 < p ∧ p < (953 + 1) ^ 2 :=
  ⟨908213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hm : 954 % 3 = 2) (hp : (2 * 954 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 954 ^ 2 < p ∧ p < (954 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_955 (hm : 955 % 3 = 2) (hp : (2 * 955 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 955 ^ 2 < p ∧ p < (955 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_956 (hm : 956 % 3 = 2) (hp : (2 * 956 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 956 ^ 2 < p ∧ p < (956 + 1) ^ 2 :=
  ⟨913943, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (hm : 957 % 3 = 2) (hp : (2 * 957 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 957 ^ 2 < p ∧ p < (957 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_958 (hm : 958 % 3 = 2) (hp : (2 * 958 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 958 ^ 2 < p ∧ p < (958 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_959 (hm : 959 % 3 = 2) (hp : (2 * 959 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 959 ^ 2 < p ∧ p < (959 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_960 (hm : 960 % 3 = 2) (hp : (2 * 960 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 960 ^ 2 < p ∧ p < (960 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_961 (hm : 961 % 3 = 2) (hp : (2 * 961 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 961 ^ 2 < p ∧ p < (961 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_962 (hm : 962 % 3 = 2) (hp : (2 * 962 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 962 ^ 2 < p ∧ p < (962 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_963 (hm : 963 % 3 = 2) (hp : (2 * 963 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 963 ^ 2 < p ∧ p < (963 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_964 (hm : 964 % 3 = 2) (hp : (2 * 964 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 964 ^ 2 < p ∧ p < (964 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_965 (hm : 965 % 3 = 2) (hp : (2 * 965 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 965 ^ 2 < p ∧ p < (965 + 1) ^ 2 :=
  ⟨931237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hm : 966 % 3 = 2) (hp : (2 * 966 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 966 ^ 2 < p ∧ p < (966 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_967 (hm : 967 % 3 = 2) (hp : (2 * 967 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 967 ^ 2 < p ∧ p < (967 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_968 (hm : 968 % 3 = 2) (hp : (2 * 968 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 968 ^ 2 < p ∧ p < (968 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_969 (hm : 969 % 3 = 2) (hp : (2 * 969 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 969 ^ 2 < p ∧ p < (969 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_970 (hm : 970 % 3 = 2) (hp : (2 * 970 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 970 ^ 2 < p ∧ p < (970 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_971 (hm : 971 % 3 = 2) (hp : (2 * 971 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 971 ^ 2 < p ∧ p < (971 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_972 (hm : 972 % 3 = 2) (hp : (2 * 972 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 972 ^ 2 < p ∧ p < (972 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_973 (hm : 973 % 3 = 2) (hp : (2 * 973 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 973 ^ 2 < p ∧ p < (973 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_974 (hm : 974 % 3 = 2) (hp : (2 * 974 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 974 ^ 2 < p ∧ p < (974 + 1) ^ 2 :=
  ⟨948707, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hm : 975 % 3 = 2) (hp : (2 * 975 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 975 ^ 2 < p ∧ p < (975 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_976 (hm : 976 % 3 = 2) (hp : (2 * 976 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 976 ^ 2 < p ∧ p < (976 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_977 (hm : 977 % 3 = 2) (hp : (2 * 977 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 977 ^ 2 < p ∧ p < (977 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_978 (hm : 978 % 3 = 2) (hp : (2 * 978 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 978 ^ 2 < p ∧ p < (978 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_979 (hm : 979 % 3 = 2) (hp : (2 * 979 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 979 ^ 2 < p ∧ p < (979 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_980 (hm : 980 % 3 = 2) (hp : (2 * 980 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 980 ^ 2 < p ∧ p < (980 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_981 (hm : 981 % 3 = 2) (hp : (2 * 981 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 981 ^ 2 < p ∧ p < (981 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_982 (hm : 982 % 3 = 2) (hp : (2 * 982 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 982 ^ 2 < p ∧ p < (982 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_983 (hm : 983 % 3 = 2) (hp : (2 * 983 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 983 ^ 2 < p ∧ p < (983 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_984 (hm : 984 % 3 = 2) (hp : (2 * 984 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 984 ^ 2 < p ∧ p < (984 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_985 (hm : 985 % 3 = 2) (hp : (2 * 985 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 985 ^ 2 < p ∧ p < (985 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_986 (hm : 986 % 3 = 2) (hp : (2 * 986 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 986 ^ 2 < p ∧ p < (986 + 1) ^ 2 :=
  ⟨972197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hm : 987 % 3 = 2) (hp : (2 * 987 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 987 ^ 2 < p ∧ p < (987 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_988 (hm : 988 % 3 = 2) (hp : (2 * 988 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 988 ^ 2 < p ∧ p < (988 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_989 (hm : 989 % 3 = 2) (hp : (2 * 989 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 989 ^ 2 < p ∧ p < (989 + 1) ^ 2 :=
  ⟨978149, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hm : 990 % 3 = 2) (hp : (2 * 990 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 990 ^ 2 < p ∧ p < (990 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_991 (hm : 991 % 3 = 2) (hp : (2 * 991 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 991 ^ 2 < p ∧ p < (991 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_992 (hm : 992 % 3 = 2) (hp : (2 * 992 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 992 ^ 2 < p ∧ p < (992 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_993 (hm : 993 % 3 = 2) (hp : (2 * 993 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 993 ^ 2 < p ∧ p < (993 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_994 (hm : 994 % 3 = 2) (hp : (2 * 994 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 994 ^ 2 < p ∧ p < (994 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_995 (hm : 995 % 3 = 2) (hp : (2 * 995 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 995 ^ 2 < p ∧ p < (995 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_996 (hm : 996 % 3 = 2) (hp : (2 * 996 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 996 ^ 2 < p ∧ p < (996 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_997 (hm : 997 % 3 = 2) (hp : (2 * 997 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 997 ^ 2 < p ∧ p < (997 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_998 (hm : 998 % 3 = 2) (hp : (2 * 998 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 998 ^ 2 < p ∧ p < (998 + 1) ^ 2 :=
  ⟨996011, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hm : 999 % 3 = 2) (hp : (2 * 999 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 999 ^ 2 < p ∧ p < (999 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1000 (hm : 1000 % 3 = 2) (hp : (2 * 1000 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1000 ^ 2 < p ∧ p < (1000 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1001 (hm : 1001 % 3 = 2) (hp : (2 * 1001 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1001 ^ 2 < p ∧ p < (1001 + 1) ^ 2 :=
  ⟨1002017, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hm : 1002 % 3 = 2) (hp : (2 * 1002 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1002 ^ 2 < p ∧ p < (1002 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1003 (hm : 1003 % 3 = 2) (hp : (2 * 1003 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1003 ^ 2 < p ∧ p < (1003 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1004 (hm : 1004 % 3 = 2) (hp : (2 * 1004 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1004 ^ 2 < p ∧ p < (1004 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1005 (hm : 1005 % 3 = 2) (hp : (2 * 1005 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1005 ^ 2 < p ∧ p < (1005 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1006 (hm : 1006 % 3 = 2) (hp : (2 * 1006 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1006 ^ 2 < p ∧ p < (1006 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1007 (hm : 1007 % 3 = 2) (hp : (2 * 1007 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1007 ^ 2 < p ∧ p < (1007 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1008 (hm : 1008 % 3 = 2) (hp : (2 * 1008 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1008 ^ 2 < p ∧ p < (1008 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1009 (hm : 1009 % 3 = 2) (hp : (2 * 1009 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1009 ^ 2 < p ∧ p < (1009 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1010 (hm : 1010 % 3 = 2) (hp : (2 * 1010 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1010 ^ 2 < p ∧ p < (1010 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1011 (hm : 1011 % 3 = 2) (hp : (2 * 1011 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1011 ^ 2 < p ∧ p < (1011 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1012 (hm : 1012 % 3 = 2) (hp : (2 * 1012 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1012 ^ 2 < p ∧ p < (1012 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1013 (hm : 1013 % 3 = 2) (hp : (2 * 1013 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1013 ^ 2 < p ∧ p < (1013 + 1) ^ 2 :=
  ⟨1026197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hm : 1014 % 3 = 2) (hp : (2 * 1014 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1014 ^ 2 < p ∧ p < (1014 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1015 (hm : 1015 % 3 = 2) (hp : (2 * 1015 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1015 ^ 2 < p ∧ p < (1015 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1016 (hm : 1016 % 3 = 2) (hp : (2 * 1016 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1016 ^ 2 < p ∧ p < (1016 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1017 (hm : 1017 % 3 = 2) (hp : (2 * 1017 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1017 ^ 2 < p ∧ p < (1017 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1018 (hm : 1018 % 3 = 2) (hp : (2 * 1018 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1018 ^ 2 < p ∧ p < (1018 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1019 (hm : 1019 % 3 = 2) (hp : (2 * 1019 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1019 ^ 2 < p ∧ p < (1019 + 1) ^ 2 :=
  ⟨1038383, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1020 (hm : 1020 % 3 = 2) (hp : (2 * 1020 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1020 ^ 2 < p ∧ p < (1020 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1021 (hm : 1021 % 3 = 2) (hp : (2 * 1021 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1021 ^ 2 < p ∧ p < (1021 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1022 (hm : 1022 % 3 = 2) (hp : (2 * 1022 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1022 ^ 2 < p ∧ p < (1022 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1023 (hm : 1023 % 3 = 2) (hp : (2 * 1023 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1023 ^ 2 < p ∧ p < (1023 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1024 (hm : 1024 % 3 = 2) (hp : (2 * 1024 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1024 ^ 2 < p ∧ p < (1024 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1025 (hm : 1025 % 3 = 2) (hp : (2 * 1025 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1025 ^ 2 < p ∧ p < (1025 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1026 (hm : 1026 % 3 = 2) (hp : (2 * 1026 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1026 ^ 2 < p ∧ p < (1026 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1027 (hm : 1027 % 3 = 2) (hp : (2 * 1027 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1027 ^ 2 < p ∧ p < (1027 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1028 (hm : 1028 % 3 = 2) (hp : (2 * 1028 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1028 ^ 2 < p ∧ p < (1028 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1029 (hm : 1029 % 3 = 2) (hp : (2 * 1029 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1029 ^ 2 < p ∧ p < (1029 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1030 (hm : 1030 % 3 = 2) (hp : (2 * 1030 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1030 ^ 2 < p ∧ p < (1030 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1031 (hm : 1031 % 3 = 2) (hp : (2 * 1031 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1031 ^ 2 < p ∧ p < (1031 + 1) ^ 2 :=
  ⟨1062977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hm : 1032 % 3 = 2) (hp : (2 * 1032 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1032 ^ 2 < p ∧ p < (1032 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1033 (hm : 1033 % 3 = 2) (hp : (2 * 1033 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1033 ^ 2 < p ∧ p < (1033 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1034 (hm : 1034 % 3 = 2) (hp : (2 * 1034 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1034 ^ 2 < p ∧ p < (1034 + 1) ^ 2 :=
  ⟨1069171, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hm : 1035 % 3 = 2) (hp : (2 * 1035 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1035 ^ 2 < p ∧ p < (1035 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1036 (hm : 1036 % 3 = 2) (hp : (2 * 1036 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1036 ^ 2 < p ∧ p < (1036 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1037 (hm : 1037 % 3 = 2) (hp : (2 * 1037 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1037 ^ 2 < p ∧ p < (1037 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1038 (hm : 1038 % 3 = 2) (hp : (2 * 1038 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1038 ^ 2 < p ∧ p < (1038 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1039 (hm : 1039 % 3 = 2) (hp : (2 * 1039 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1039 ^ 2 < p ∧ p < (1039 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1040 (hm : 1040 % 3 = 2) (hp : (2 * 1040 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1040 ^ 2 < p ∧ p < (1040 + 1) ^ 2 :=
  ⟨1081631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hm : 1041 % 3 = 2) (hp : (2 * 1041 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1041 ^ 2 < p ∧ p < (1041 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1042 (hm : 1042 % 3 = 2) (hp : (2 * 1042 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1042 ^ 2 < p ∧ p < (1042 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1043 (hm : 1043 % 3 = 2) (hp : (2 * 1043 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1043 ^ 2 < p ∧ p < (1043 + 1) ^ 2 :=
  ⟨1087861, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hm : 1044 % 3 = 2) (hp : (2 * 1044 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1044 ^ 2 < p ∧ p < (1044 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1045 (hm : 1045 % 3 = 2) (hp : (2 * 1045 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1045 ^ 2 < p ∧ p < (1045 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1046 (hm : 1046 % 3 = 2) (hp : (2 * 1046 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1046 ^ 2 < p ∧ p < (1046 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1047 (hm : 1047 % 3 = 2) (hp : (2 * 1047 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1047 ^ 2 < p ∧ p < (1047 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1048 (hm : 1048 % 3 = 2) (hp : (2 * 1048 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1048 ^ 2 < p ∧ p < (1048 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1049 (hm : 1049 % 3 = 2) (hp : (2 * 1049 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1049 ^ 2 < p ∧ p < (1049 + 1) ^ 2 :=
  ⟨1100419, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1050 (hm : 1050 % 3 = 2) (hp : (2 * 1050 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1050 ^ 2 < p ∧ p < (1050 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1051 (hm : 1051 % 3 = 2) (hp : (2 * 1051 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1051 ^ 2 < p ∧ p < (1051 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1052 (hm : 1052 % 3 = 2) (hp : (2 * 1052 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1052 ^ 2 < p ∧ p < (1052 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1053 (hm : 1053 % 3 = 2) (hp : (2 * 1053 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1053 ^ 2 < p ∧ p < (1053 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1054 (hm : 1054 % 3 = 2) (hp : (2 * 1054 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1054 ^ 2 < p ∧ p < (1054 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1055 (hm : 1055 % 3 = 2) (hp : (2 * 1055 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1055 ^ 2 < p ∧ p < (1055 + 1) ^ 2 :=
  ⟨1113029, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1056 (hm : 1056 % 3 = 2) (hp : (2 * 1056 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1056 ^ 2 < p ∧ p < (1056 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1057 (hm : 1057 % 3 = 2) (hp : (2 * 1057 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1057 ^ 2 < p ∧ p < (1057 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1058 (hm : 1058 % 3 = 2) (hp : (2 * 1058 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1058 ^ 2 < p ∧ p < (1058 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1059 (hm : 1059 % 3 = 2) (hp : (2 * 1059 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1059 ^ 2 < p ∧ p < (1059 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1060 (hm : 1060 % 3 = 2) (hp : (2 * 1060 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1060 ^ 2 < p ∧ p < (1060 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1061 (hm : 1061 % 3 = 2) (hp : (2 * 1061 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1061 ^ 2 < p ∧ p < (1061 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1062 (hm : 1062 % 3 = 2) (hp : (2 * 1062 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1062 ^ 2 < p ∧ p < (1062 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1063 (hm : 1063 % 3 = 2) (hp : (2 * 1063 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1063 ^ 2 < p ∧ p < (1063 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1064 (hm : 1064 % 3 = 2) (hp : (2 * 1064 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1064 ^ 2 < p ∧ p < (1064 + 1) ^ 2 :=
  ⟨1132123, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hm : 1065 % 3 = 2) (hp : (2 * 1065 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1065 ^ 2 < p ∧ p < (1065 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1066 (hm : 1066 % 3 = 2) (hp : (2 * 1066 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1066 ^ 2 < p ∧ p < (1066 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1067 (hm : 1067 % 3 = 2) (hp : (2 * 1067 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1067 ^ 2 < p ∧ p < (1067 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1068 (hm : 1068 % 3 = 2) (hp : (2 * 1068 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1068 ^ 2 < p ∧ p < (1068 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1069 (hm : 1069 % 3 = 2) (hp : (2 * 1069 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1069 ^ 2 < p ∧ p < (1069 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1070 (hm : 1070 % 3 = 2) (hp : (2 * 1070 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1070 ^ 2 < p ∧ p < (1070 + 1) ^ 2 :=
  ⟨1144901, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hm : 1071 % 3 = 2) (hp : (2 * 1071 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1071 ^ 2 < p ∧ p < (1071 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1072 (hm : 1072 % 3 = 2) (hp : (2 * 1072 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1072 ^ 2 < p ∧ p < (1072 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1073 (hm : 1073 % 3 = 2) (hp : (2 * 1073 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1073 ^ 2 < p ∧ p < (1073 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1074 (hm : 1074 % 3 = 2) (hp : (2 * 1074 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1074 ^ 2 < p ∧ p < (1074 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1075 (hm : 1075 % 3 = 2) (hp : (2 * 1075 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1075 ^ 2 < p ∧ p < (1075 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1076 (hm : 1076 % 3 = 2) (hp : (2 * 1076 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1076 ^ 2 < p ∧ p < (1076 + 1) ^ 2 :=
  ⟨1157791, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hm : 1077 % 3 = 2) (hp : (2 * 1077 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1077 ^ 2 < p ∧ p < (1077 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1078 (hm : 1078 % 3 = 2) (hp : (2 * 1078 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1078 ^ 2 < p ∧ p < (1078 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1079 (hm : 1079 % 3 = 2) (hp : (2 * 1079 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1079 ^ 2 < p ∧ p < (1079 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1080 (hm : 1080 % 3 = 2) (hp : (2 * 1080 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1080 ^ 2 < p ∧ p < (1080 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1081 (hm : 1081 % 3 = 2) (hp : (2 * 1081 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1081 ^ 2 < p ∧ p < (1081 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1082 (hm : 1082 % 3 = 2) (hp : (2 * 1082 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1082 ^ 2 < p ∧ p < (1082 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1083 (hm : 1083 % 3 = 2) (hp : (2 * 1083 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1083 ^ 2 < p ∧ p < (1083 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1084 (hm : 1084 % 3 = 2) (hp : (2 * 1084 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1084 ^ 2 < p ∧ p < (1084 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1085 (hm : 1085 % 3 = 2) (hp : (2 * 1085 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1085 ^ 2 < p ∧ p < (1085 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1086 (hm : 1086 % 3 = 2) (hp : (2 * 1086 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1086 ^ 2 < p ∧ p < (1086 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1087 (hm : 1087 % 3 = 2) (hp : (2 * 1087 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1087 ^ 2 < p ∧ p < (1087 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1088 (hm : 1088 % 3 = 2) (hp : (2 * 1088 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1088 ^ 2 < p ∧ p < (1088 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1089 (hm : 1089 % 3 = 2) (hp : (2 * 1089 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1089 ^ 2 < p ∧ p < (1089 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1090 (hm : 1090 % 3 = 2) (hp : (2 * 1090 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1090 ^ 2 < p ∧ p < (1090 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1091 (hm : 1091 % 3 = 2) (hp : (2 * 1091 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1091 ^ 2 < p ∧ p < (1091 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1092 (hm : 1092 % 3 = 2) (hp : (2 * 1092 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1092 ^ 2 < p ∧ p < (1092 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1093 (hm : 1093 % 3 = 2) (hp : (2 * 1093 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1093 ^ 2 < p ∧ p < (1093 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1094 (hm : 1094 % 3 = 2) (hp : (2 * 1094 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1094 ^ 2 < p ∧ p < (1094 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1095 (hm : 1095 % 3 = 2) (hp : (2 * 1095 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1095 ^ 2 < p ∧ p < (1095 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1096 (hm : 1096 % 3 = 2) (hp : (2 * 1096 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1096 ^ 2 < p ∧ p < (1096 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1097 (hm : 1097 % 3 = 2) (hp : (2 * 1097 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1097 ^ 2 < p ∧ p < (1097 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)
private theorem exists_1098 (hm : 1098 % 3 = 2) (hp : (2 * 1098 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1098 ^ 2 < p ∧ p < (1098 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1099 (hm : 1099 % 3 = 2) (hp : (2 * 1099 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1099 ^ 2 < p ∧ p < (1099 + 1) ^ 2 :=
  by exact absurd hm (by decide)
private theorem exists_1100 (hm : 1100 % 3 = 2) (hp : (2 * 1100 + 1).Prime) : ∃ p : ℕ, p.Prime ∧ 1100 ^ 2 < p ∧ p < (1100 + 1) ^ 2 :=
  by exact absurd hp (by norm_num)

private theorem block_951_975 (k : ℕ) (hlo : 951 ≤ k) (hhi : k ≤ 975) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_951 h0 h1
  · exact exists_952 h0 h1
  · exact exists_953 h0 h1
  · exact exists_954 h0 h1
  · exact exists_955 h0 h1
  · exact exists_956 h0 h1
  · exact exists_957 h0 h1
  · exact exists_958 h0 h1
  · exact exists_959 h0 h1
  · exact exists_960 h0 h1
  · exact exists_961 h0 h1
  · exact exists_962 h0 h1
  · exact exists_963 h0 h1
  · exact exists_964 h0 h1
  · exact exists_965 h0 h1
  · exact exists_966 h0 h1
  · exact exists_967 h0 h1
  · exact exists_968 h0 h1
  · exact exists_969 h0 h1
  · exact exists_970 h0 h1
  · exact exists_971 h0 h1
  · exact exists_972 h0 h1
  · exact exists_973 h0 h1
  · exact exists_974 h0 h1
  · exact exists_975 h0 h1
private theorem block_976_1000 (k : ℕ) (hlo : 976 ≤ k) (hhi : k ≤ 1000) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_976 h0 h1
  · exact exists_977 h0 h1
  · exact exists_978 h0 h1
  · exact exists_979 h0 h1
  · exact exists_980 h0 h1
  · exact exists_981 h0 h1
  · exact exists_982 h0 h1
  · exact exists_983 h0 h1
  · exact exists_984 h0 h1
  · exact exists_985 h0 h1
  · exact exists_986 h0 h1
  · exact exists_987 h0 h1
  · exact exists_988 h0 h1
  · exact exists_989 h0 h1
  · exact exists_990 h0 h1
  · exact exists_991 h0 h1
  · exact exists_992 h0 h1
  · exact exists_993 h0 h1
  · exact exists_994 h0 h1
  · exact exists_995 h0 h1
  · exact exists_996 h0 h1
  · exact exists_997 h0 h1
  · exact exists_998 h0 h1
  · exact exists_999 h0 h1
  · exact exists_1000 h0 h1
private theorem block_1001_1025 (k : ℕ) (hlo : 1001 ≤ k) (hhi : k ≤ 1025) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1001 h0 h1
  · exact exists_1002 h0 h1
  · exact exists_1003 h0 h1
  · exact exists_1004 h0 h1
  · exact exists_1005 h0 h1
  · exact exists_1006 h0 h1
  · exact exists_1007 h0 h1
  · exact exists_1008 h0 h1
  · exact exists_1009 h0 h1
  · exact exists_1010 h0 h1
  · exact exists_1011 h0 h1
  · exact exists_1012 h0 h1
  · exact exists_1013 h0 h1
  · exact exists_1014 h0 h1
  · exact exists_1015 h0 h1
  · exact exists_1016 h0 h1
  · exact exists_1017 h0 h1
  · exact exists_1018 h0 h1
  · exact exists_1019 h0 h1
  · exact exists_1020 h0 h1
  · exact exists_1021 h0 h1
  · exact exists_1022 h0 h1
  · exact exists_1023 h0 h1
  · exact exists_1024 h0 h1
  · exact exists_1025 h0 h1
private theorem block_1026_1050 (k : ℕ) (hlo : 1026 ≤ k) (hhi : k ≤ 1050) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1026 h0 h1
  · exact exists_1027 h0 h1
  · exact exists_1028 h0 h1
  · exact exists_1029 h0 h1
  · exact exists_1030 h0 h1
  · exact exists_1031 h0 h1
  · exact exists_1032 h0 h1
  · exact exists_1033 h0 h1
  · exact exists_1034 h0 h1
  · exact exists_1035 h0 h1
  · exact exists_1036 h0 h1
  · exact exists_1037 h0 h1
  · exact exists_1038 h0 h1
  · exact exists_1039 h0 h1
  · exact exists_1040 h0 h1
  · exact exists_1041 h0 h1
  · exact exists_1042 h0 h1
  · exact exists_1043 h0 h1
  · exact exists_1044 h0 h1
  · exact exists_1045 h0 h1
  · exact exists_1046 h0 h1
  · exact exists_1047 h0 h1
  · exact exists_1048 h0 h1
  · exact exists_1049 h0 h1
  · exact exists_1050 h0 h1
private theorem block_1051_1075 (k : ℕ) (hlo : 1051 ≤ k) (hhi : k ≤ 1075) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1051 h0 h1
  · exact exists_1052 h0 h1
  · exact exists_1053 h0 h1
  · exact exists_1054 h0 h1
  · exact exists_1055 h0 h1
  · exact exists_1056 h0 h1
  · exact exists_1057 h0 h1
  · exact exists_1058 h0 h1
  · exact exists_1059 h0 h1
  · exact exists_1060 h0 h1
  · exact exists_1061 h0 h1
  · exact exists_1062 h0 h1
  · exact exists_1063 h0 h1
  · exact exists_1064 h0 h1
  · exact exists_1065 h0 h1
  · exact exists_1066 h0 h1
  · exact exists_1067 h0 h1
  · exact exists_1068 h0 h1
  · exact exists_1069 h0 h1
  · exact exists_1070 h0 h1
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
private theorem block_1076_1100 (k : ℕ) (hlo : 1076 ≤ k) (hhi : k ≤ 1100) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  interval_cases k
  · exact exists_1076 h0 h1
  · exact exists_1077 h0 h1
  · exact exists_1078 h0 h1
  · exact exists_1079 h0 h1
  · exact exists_1080 h0 h1
  · exact exists_1081 h0 h1
  · exact exists_1082 h0 h1
  · exact exists_1083 h0 h1
  · exact exists_1084 h0 h1
  · exact exists_1085 h0 h1
  · exact exists_1086 h0 h1
  · exact exists_1087 h0 h1
  · exact exists_1088 h0 h1
  · exact exists_1089 h0 h1
  · exact exists_1090 h0 h1
  · exact exists_1091 h0 h1
  · exact exists_1092 h0 h1
  · exact exists_1093 h0 h1
  · exact exists_1094 h0 h1
  · exact exists_1095 h0 h1
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1

private theorem of_range (k : ℕ) (hlo : 951 ≤ k) (hN : k ≤ 1100) (h0 : k % 3 = 2) (h1 : (2 * k + 1).Prime) :
    ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 976 with h976 | h976
  · exact block_951_975 k hlo (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge k 1001 with h1001 | h1001
  · exact block_976_1000 k h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge k 1026 with h1026 | h1026
  · exact block_1001_1025 k h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  rcases Nat.lt_or_ge k 1051 with h1051 | h1051
  · exact block_1026_1050 k h1026 (Nat.lt_succ_iff.mp h1051) h0 h1
  rcases Nat.lt_or_ge k 1076 with h1076 | h1076
  · exact block_1051_1075 k h1051 (Nat.lt_succ_iff.mp h1076) h0 h1
  exact block_1076_1100 k h1076 hN h0 h1

def H1 : Prop := ∀ k : ℕ, 950 < k → k ≤ 1100 → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

def H2 : Prop := ∀ k : ℕ, 1100 < k → k % 3 = 2 → (2 * k + 1).Prime → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

theorem H1_holds : H1 := by
  intro k hlo hhi h0 h1
  have hl : 951 ≤ k := by omega
  exact of_range k hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0 a1
  by_cases hle : k ≤ 1100
  · exact h1 k hlo hle a0 a1
  · exact h2 k (by omega) a0 a1

end OMA.R_oeis_a111252_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

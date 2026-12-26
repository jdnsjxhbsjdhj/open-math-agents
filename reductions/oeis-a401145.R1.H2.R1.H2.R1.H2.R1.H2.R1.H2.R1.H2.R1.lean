import OMAReductions.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a401145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (he : Even 951) (h1 : ¬ Nat.Prime (2 * 951 - 1)) (h2 : ¬ Nat.Prime (3 * 951 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 951 ∧ Nat.Prime (951 + a * (951 - a)) :=
  absurd he (by decide)
private theorem exists_952 (he : Even 952) (h1 : ¬ Nat.Prime (2 * 952 - 1)) (h2 : ¬ Nat.Prime (3 * 952 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 952 ∧ Nat.Prime (952 + a * (952 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (he : Even 953) (h1 : ¬ Nat.Prime (2 * 953 - 1)) (h2 : ¬ Nat.Prime (3 * 953 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 953 ∧ Nat.Prime (953 + a * (953 - a)) :=
  absurd he (by decide)
private theorem exists_954 (he : Even 954) (h1 : ¬ Nat.Prime (2 * 954 - 1)) (h2 : ¬ Nat.Prime (3 * 954 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 954 ∧ Nat.Prime (954 + a * (954 - a)) :=
  absurd (by norm_num) h1
private theorem exists_955 (he : Even 955) (h1 : ¬ Nat.Prime (2 * 955 - 1)) (h2 : ¬ Nat.Prime (3 * 955 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 955 ∧ Nat.Prime (955 + a * (955 - a)) :=
  absurd he (by decide)
private theorem exists_956 (he : Even 956) (h1 : ¬ Nat.Prime (2 * 956 - 1)) (h2 : ¬ Nat.Prime (3 * 956 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 956 ∧ Nat.Prime (956 + a * (956 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_957 (he : Even 957) (h1 : ¬ Nat.Prime (2 * 957 - 1)) (h2 : ¬ Nat.Prime (3 * 957 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 957 ∧ Nat.Prime (957 + a * (957 - a)) :=
  absurd he (by decide)
private theorem exists_958 (he : Even 958) (h1 : ¬ Nat.Prime (2 * 958 - 1)) (h2 : ¬ Nat.Prime (3 * 958 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 958 ∧ Nat.Prime (958 + a * (958 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (he : Even 959) (h1 : ¬ Nat.Prime (2 * 959 - 1)) (h2 : ¬ Nat.Prime (3 * 959 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 959 ∧ Nat.Prime (959 + a * (959 - a)) :=
  absurd he (by decide)
private theorem exists_960 (he : Even 960) (h1 : ¬ Nat.Prime (2 * 960 - 1)) (h2 : ¬ Nat.Prime (3 * 960 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 960 ∧ Nat.Prime (960 + a * (960 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (he : Even 961) (h1 : ¬ Nat.Prime (2 * 961 - 1)) (h2 : ¬ Nat.Prime (3 * 961 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 961 ∧ Nat.Prime (961 + a * (961 - a)) :=
  absurd he (by decide)
private theorem exists_962 (he : Even 962) (h1 : ¬ Nat.Prime (2 * 962 - 1)) (h2 : ¬ Nat.Prime (3 * 962 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 962 ∧ Nat.Prime (962 + a * (962 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (he : Even 963) (h1 : ¬ Nat.Prime (2 * 963 - 1)) (h2 : ¬ Nat.Prime (3 * 963 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 963 ∧ Nat.Prime (963 + a * (963 - a)) :=
  absurd he (by decide)
private theorem exists_964 (he : Even 964) (h1 : ¬ Nat.Prime (2 * 964 - 1)) (h2 : ¬ Nat.Prime (3 * 964 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 964 ∧ Nat.Prime (964 + a * (964 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (he : Even 965) (h1 : ¬ Nat.Prime (2 * 965 - 1)) (h2 : ¬ Nat.Prime (3 * 965 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 965 ∧ Nat.Prime (965 + a * (965 - a)) :=
  absurd he (by decide)
private theorem exists_966 (he : Even 966) (h1 : ¬ Nat.Prime (2 * 966 - 1)) (h2 : ¬ Nat.Prime (3 * 966 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 966 ∧ Nat.Prime (966 + a * (966 - a)) :=
  absurd (by norm_num) h1
private theorem exists_967 (he : Even 967) (h1 : ¬ Nat.Prime (2 * 967 - 1)) (h2 : ¬ Nat.Prime (3 * 967 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 967 ∧ Nat.Prime (967 + a * (967 - a)) :=
  absurd he (by decide)
private theorem exists_968 (he : Even 968) (h1 : ¬ Nat.Prime (2 * 968 - 1)) (h2 : ¬ Nat.Prime (3 * 968 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 968 ∧ Nat.Prime (968 + a * (968 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (he : Even 969) (h1 : ¬ Nat.Prime (2 * 969 - 1)) (h2 : ¬ Nat.Prime (3 * 969 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 969 ∧ Nat.Prime (969 + a * (969 - a)) :=
  absurd he (by decide)
private theorem exists_970 (he : Even 970) (h1 : ¬ Nat.Prime (2 * 970 - 1)) (h2 : ¬ Nat.Prime (3 * 970 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 970 ∧ Nat.Prime (970 + a * (970 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (he : Even 971) (h1 : ¬ Nat.Prime (2 * 971 - 1)) (h2 : ¬ Nat.Prime (3 * 971 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 971 ∧ Nat.Prime (971 + a * (971 - a)) :=
  absurd he (by decide)
private theorem exists_972 (he : Even 972) (h1 : ¬ Nat.Prime (2 * 972 - 1)) (h2 : ¬ Nat.Prime (3 * 972 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 972 ∧ Nat.Prime (972 + a * (972 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (he : Even 973) (h1 : ¬ Nat.Prime (2 * 973 - 1)) (h2 : ¬ Nat.Prime (3 * 973 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 973 ∧ Nat.Prime (973 + a * (973 - a)) :=
  absurd he (by decide)
private theorem exists_974 (he : Even 974) (h1 : ¬ Nat.Prime (2 * 974 - 1)) (h2 : ¬ Nat.Prime (3 * 974 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 974 ∧ Nat.Prime (974 + a * (974 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (he : Even 975) (h1 : ¬ Nat.Prime (2 * 975 - 1)) (h2 : ¬ Nat.Prime (3 * 975 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 975 ∧ Nat.Prime (975 + a * (975 - a)) :=
  absurd he (by decide)
private theorem exists_976 (he : Even 976) (h1 : ¬ Nat.Prime (2 * 976 - 1)) (h2 : ¬ Nat.Prime (3 * 976 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 976 ∧ Nat.Prime (976 + a * (976 - a)) :=
  absurd (by norm_num) h1
private theorem exists_977 (he : Even 977) (h1 : ¬ Nat.Prime (2 * 977 - 1)) (h2 : ¬ Nat.Prime (3 * 977 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 977 ∧ Nat.Prime (977 + a * (977 - a)) :=
  absurd he (by decide)
private theorem exists_978 (he : Even 978) (h1 : ¬ Nat.Prime (2 * 978 - 1)) (h2 : ¬ Nat.Prime (3 * 978 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 978 ∧ Nat.Prime (978 + a * (978 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (he : Even 979) (h1 : ¬ Nat.Prime (2 * 979 - 1)) (h2 : ¬ Nat.Prime (3 * 979 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 979 ∧ Nat.Prime (979 + a * (979 - a)) :=
  absurd he (by decide)
private theorem exists_980 (he : Even 980) (h1 : ¬ Nat.Prime (2 * 980 - 1)) (h2 : ¬ Nat.Prime (3 * 980 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 980 ∧ Nat.Prime (980 + a * (980 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (he : Even 981) (h1 : ¬ Nat.Prime (2 * 981 - 1)) (h2 : ¬ Nat.Prime (3 * 981 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 981 ∧ Nat.Prime (981 + a * (981 - a)) :=
  absurd he (by decide)
private theorem exists_982 (he : Even 982) (h1 : ¬ Nat.Prime (2 * 982 - 1)) (h2 : ¬ Nat.Prime (3 * 982 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 982 ∧ Nat.Prime (982 + a * (982 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (he : Even 983) (h1 : ¬ Nat.Prime (2 * 983 - 1)) (h2 : ¬ Nat.Prime (3 * 983 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 983 ∧ Nat.Prime (983 + a * (983 - a)) :=
  absurd he (by decide)
private theorem exists_984 (he : Even 984) (h1 : ¬ Nat.Prime (2 * 984 - 1)) (h2 : ¬ Nat.Prime (3 * 984 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 984 ∧ Nat.Prime (984 + a * (984 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (he : Even 985) (h1 : ¬ Nat.Prime (2 * 985 - 1)) (h2 : ¬ Nat.Prime (3 * 985 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 985 ∧ Nat.Prime (985 + a * (985 - a)) :=
  absurd he (by decide)
private theorem exists_986 (he : Even 986) (h1 : ¬ Nat.Prime (2 * 986 - 1)) (h2 : ¬ Nat.Prime (3 * 986 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 986 ∧ Nat.Prime (986 + a * (986 - a)) :=
  ⟨15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (he : Even 987) (h1 : ¬ Nat.Prime (2 * 987 - 1)) (h2 : ¬ Nat.Prime (3 * 987 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 987 ∧ Nat.Prime (987 + a * (987 - a)) :=
  absurd he (by decide)
private theorem exists_988 (he : Even 988) (h1 : ¬ Nat.Prime (2 * 988 - 1)) (h2 : ¬ Nat.Prime (3 * 988 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 988 ∧ Nat.Prime (988 + a * (988 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (he : Even 989) (h1 : ¬ Nat.Prime (2 * 989 - 1)) (h2 : ¬ Nat.Prime (3 * 989 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 989 ∧ Nat.Prime (989 + a * (989 - a)) :=
  absurd he (by decide)
private theorem exists_990 (he : Even 990) (h1 : ¬ Nat.Prime (2 * 990 - 1)) (h2 : ¬ Nat.Prime (3 * 990 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 990 ∧ Nat.Prime (990 + a * (990 - a)) :=
  absurd (by norm_num) h1
private theorem exists_991 (he : Even 991) (h1 : ¬ Nat.Prime (2 * 991 - 1)) (h2 : ¬ Nat.Prime (3 * 991 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 991 ∧ Nat.Prime (991 + a * (991 - a)) :=
  absurd he (by decide)
private theorem exists_992 (he : Even 992) (h1 : ¬ Nat.Prime (2 * 992 - 1)) (h2 : ¬ Nat.Prime (3 * 992 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 992 ∧ Nat.Prime (992 + a * (992 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (he : Even 993) (h1 : ¬ Nat.Prime (2 * 993 - 1)) (h2 : ¬ Nat.Prime (3 * 993 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 993 ∧ Nat.Prime (993 + a * (993 - a)) :=
  absurd he (by decide)
private theorem exists_994 (he : Even 994) (h1 : ¬ Nat.Prime (2 * 994 - 1)) (h2 : ¬ Nat.Prime (3 * 994 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 994 ∧ Nat.Prime (994 + a * (994 - a)) :=
  absurd (by norm_num) h1
private theorem exists_995 (he : Even 995) (h1 : ¬ Nat.Prime (2 * 995 - 1)) (h2 : ¬ Nat.Prime (3 * 995 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 995 ∧ Nat.Prime (995 + a * (995 - a)) :=
  absurd he (by decide)
private theorem exists_996 (he : Even 996) (h1 : ¬ Nat.Prime (2 * 996 - 1)) (h2 : ¬ Nat.Prime (3 * 996 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 996 ∧ Nat.Prime (996 + a * (996 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (he : Even 997) (h1 : ¬ Nat.Prime (2 * 997 - 1)) (h2 : ¬ Nat.Prime (3 * 997 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 997 ∧ Nat.Prime (997 + a * (997 - a)) :=
  absurd he (by decide)
private theorem exists_998 (he : Even 998) (h1 : ¬ Nat.Prime (2 * 998 - 1)) (h2 : ¬ Nat.Prime (3 * 998 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 998 ∧ Nat.Prime (998 + a * (998 - a)) :=
  ⟨33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (he : Even 999) (h1 : ¬ Nat.Prime (2 * 999 - 1)) (h2 : ¬ Nat.Prime (3 * 999 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 999 ∧ Nat.Prime (999 + a * (999 - a)) :=
  absurd he (by decide)
private theorem exists_1000 (he : Even 1000) (h1 : ¬ Nat.Prime (2 * 1000 - 1)) (h2 : ¬ Nat.Prime (3 * 1000 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1000 ∧ Nat.Prime (1000 + a * (1000 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1001 (he : Even 1001) (h1 : ¬ Nat.Prime (2 * 1001 - 1)) (h2 : ¬ Nat.Prime (3 * 1001 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1001 ∧ Nat.Prime (1001 + a * (1001 - a)) :=
  absurd he (by decide)
private theorem exists_1002 (he : Even 1002) (h1 : ¬ Nat.Prime (2 * 1002 - 1)) (h2 : ¬ Nat.Prime (3 * 1002 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1002 ∧ Nat.Prime (1002 + a * (1002 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1003 (he : Even 1003) (h1 : ¬ Nat.Prime (2 * 1003 - 1)) (h2 : ¬ Nat.Prime (3 * 1003 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1003 ∧ Nat.Prime (1003 + a * (1003 - a)) :=
  absurd he (by decide)
private theorem exists_1004 (he : Even 1004) (h1 : ¬ Nat.Prime (2 * 1004 - 1)) (h2 : ¬ Nat.Prime (3 * 1004 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1004 ∧ Nat.Prime (1004 + a * (1004 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : Even 1005) (h1 : ¬ Nat.Prime (2 * 1005 - 1)) (h2 : ¬ Nat.Prime (3 * 1005 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1005 ∧ Nat.Prime (1005 + a * (1005 - a)) :=
  absurd he (by decide)
private theorem exists_1006 (he : Even 1006) (h1 : ¬ Nat.Prime (2 * 1006 - 1)) (h2 : ¬ Nat.Prime (3 * 1006 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1006 ∧ Nat.Prime (1006 + a * (1006 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1007 (he : Even 1007) (h1 : ¬ Nat.Prime (2 * 1007 - 1)) (h2 : ¬ Nat.Prime (3 * 1007 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1007 ∧ Nat.Prime (1007 + a * (1007 - a)) :=
  absurd he (by decide)
private theorem exists_1008 (he : Even 1008) (h1 : ¬ Nat.Prime (2 * 1008 - 1)) (h2 : ¬ Nat.Prime (3 * 1008 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1008 ∧ Nat.Prime (1008 + a * (1008 - a)) :=
  ⟨23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (he : Even 1009) (h1 : ¬ Nat.Prime (2 * 1009 - 1)) (h2 : ¬ Nat.Prime (3 * 1009 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1009 ∧ Nat.Prime (1009 + a * (1009 - a)) :=
  absurd he (by decide)
private theorem exists_1010 (he : Even 1010) (h1 : ¬ Nat.Prime (2 * 1010 - 1)) (h2 : ¬ Nat.Prime (3 * 1010 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1010 ∧ Nat.Prime (1010 + a * (1010 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : Even 1011) (h1 : ¬ Nat.Prime (2 * 1011 - 1)) (h2 : ¬ Nat.Prime (3 * 1011 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1011 ∧ Nat.Prime (1011 + a * (1011 - a)) :=
  absurd he (by decide)
private theorem exists_1012 (he : Even 1012) (h1 : ¬ Nat.Prime (2 * 1012 - 1)) (h2 : ¬ Nat.Prime (3 * 1012 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1012 ∧ Nat.Prime (1012 + a * (1012 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : Even 1013) (h1 : ¬ Nat.Prime (2 * 1013 - 1)) (h2 : ¬ Nat.Prime (3 * 1013 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1013 ∧ Nat.Prime (1013 + a * (1013 - a)) :=
  absurd he (by decide)
private theorem exists_1014 (he : Even 1014) (h1 : ¬ Nat.Prime (2 * 1014 - 1)) (h2 : ¬ Nat.Prime (3 * 1014 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1014 ∧ Nat.Prime (1014 + a * (1014 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1015 (he : Even 1015) (h1 : ¬ Nat.Prime (2 * 1015 - 1)) (h2 : ¬ Nat.Prime (3 * 1015 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1015 ∧ Nat.Prime (1015 + a * (1015 - a)) :=
  absurd he (by decide)
private theorem exists_1016 (he : Even 1016) (h1 : ¬ Nat.Prime (2 * 1016 - 1)) (h2 : ¬ Nat.Prime (3 * 1016 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1016 ∧ Nat.Prime (1016 + a * (1016 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : Even 1017) (h1 : ¬ Nat.Prime (2 * 1017 - 1)) (h2 : ¬ Nat.Prime (3 * 1017 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1017 ∧ Nat.Prime (1017 + a * (1017 - a)) :=
  absurd he (by decide)
private theorem exists_1018 (he : Even 1018) (h1 : ¬ Nat.Prime (2 * 1018 - 1)) (h2 : ¬ Nat.Prime (3 * 1018 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1018 ∧ Nat.Prime (1018 + a * (1018 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : Even 1019) (h1 : ¬ Nat.Prime (2 * 1019 - 1)) (h2 : ¬ Nat.Prime (3 * 1019 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1019 ∧ Nat.Prime (1019 + a * (1019 - a)) :=
  absurd he (by decide)
private theorem exists_1020 (he : Even 1020) (h1 : ¬ Nat.Prime (2 * 1020 - 1)) (h2 : ¬ Nat.Prime (3 * 1020 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1020 ∧ Nat.Prime (1020 + a * (1020 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1021 (he : Even 1021) (h1 : ¬ Nat.Prime (2 * 1021 - 1)) (h2 : ¬ Nat.Prime (3 * 1021 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1021 ∧ Nat.Prime (1021 + a * (1021 - a)) :=
  absurd he (by decide)
private theorem exists_1022 (he : Even 1022) (h1 : ¬ Nat.Prime (2 * 1022 - 1)) (h2 : ¬ Nat.Prime (3 * 1022 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1022 ∧ Nat.Prime (1022 + a * (1022 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : Even 1023) (h1 : ¬ Nat.Prime (2 * 1023 - 1)) (h2 : ¬ Nat.Prime (3 * 1023 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1023 ∧ Nat.Prime (1023 + a * (1023 - a)) :=
  absurd he (by decide)
private theorem exists_1024 (he : Even 1024) (h1 : ¬ Nat.Prime (2 * 1024 - 1)) (h2 : ¬ Nat.Prime (3 * 1024 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1024 ∧ Nat.Prime (1024 + a * (1024 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : Even 1025) (h1 : ¬ Nat.Prime (2 * 1025 - 1)) (h2 : ¬ Nat.Prime (3 * 1025 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1025 ∧ Nat.Prime (1025 + a * (1025 - a)) :=
  absurd he (by decide)
private theorem exists_1026 (he : Even 1026) (h1 : ¬ Nat.Prime (2 * 1026 - 1)) (h2 : ¬ Nat.Prime (3 * 1026 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1026 ∧ Nat.Prime (1026 + a * (1026 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1027 (he : Even 1027) (h1 : ¬ Nat.Prime (2 * 1027 - 1)) (h2 : ¬ Nat.Prime (3 * 1027 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1027 ∧ Nat.Prime (1027 + a * (1027 - a)) :=
  absurd he (by decide)
private theorem exists_1028 (he : Even 1028) (h1 : ¬ Nat.Prime (2 * 1028 - 1)) (h2 : ¬ Nat.Prime (3 * 1028 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1028 ∧ Nat.Prime (1028 + a * (1028 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : Even 1029) (h1 : ¬ Nat.Prime (2 * 1029 - 1)) (h2 : ¬ Nat.Prime (3 * 1029 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1029 ∧ Nat.Prime (1029 + a * (1029 - a)) :=
  absurd he (by decide)
private theorem exists_1030 (he : Even 1030) (h1 : ¬ Nat.Prime (2 * 1030 - 1)) (h2 : ¬ Nat.Prime (3 * 1030 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1030 ∧ Nat.Prime (1030 + a * (1030 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : Even 1031) (h1 : ¬ Nat.Prime (2 * 1031 - 1)) (h2 : ¬ Nat.Prime (3 * 1031 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1031 ∧ Nat.Prime (1031 + a * (1031 - a)) :=
  absurd he (by decide)
private theorem exists_1032 (he : Even 1032) (h1 : ¬ Nat.Prime (2 * 1032 - 1)) (h2 : ¬ Nat.Prime (3 * 1032 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1032 ∧ Nat.Prime (1032 + a * (1032 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1033 (he : Even 1033) (h1 : ¬ Nat.Prime (2 * 1033 - 1)) (h2 : ¬ Nat.Prime (3 * 1033 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1033 ∧ Nat.Prime (1033 + a * (1033 - a)) :=
  absurd he (by decide)
private theorem exists_1034 (he : Even 1034) (h1 : ¬ Nat.Prime (2 * 1034 - 1)) (h2 : ¬ Nat.Prime (3 * 1034 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1034 ∧ Nat.Prime (1034 + a * (1034 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (he : Even 1035) (h1 : ¬ Nat.Prime (2 * 1035 - 1)) (h2 : ¬ Nat.Prime (3 * 1035 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1035 ∧ Nat.Prime (1035 + a * (1035 - a)) :=
  absurd he (by decide)
private theorem exists_1036 (he : Even 1036) (h1 : ¬ Nat.Prime (2 * 1036 - 1)) (h2 : ¬ Nat.Prime (3 * 1036 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1036 ∧ Nat.Prime (1036 + a * (1036 - a)) :=
  ⟨19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : Even 1037) (h1 : ¬ Nat.Prime (2 * 1037 - 1)) (h2 : ¬ Nat.Prime (3 * 1037 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1037 ∧ Nat.Prime (1037 + a * (1037 - a)) :=
  absurd he (by decide)
private theorem exists_1038 (he : Even 1038) (h1 : ¬ Nat.Prime (2 * 1038 - 1)) (h2 : ¬ Nat.Prime (3 * 1038 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1038 ∧ Nat.Prime (1038 + a * (1038 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : Even 1039) (h1 : ¬ Nat.Prime (2 * 1039 - 1)) (h2 : ¬ Nat.Prime (3 * 1039 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1039 ∧ Nat.Prime (1039 + a * (1039 - a)) :=
  absurd he (by decide)
private theorem exists_1040 (he : Even 1040) (h1 : ¬ Nat.Prime (2 * 1040 - 1)) (h2 : ¬ Nat.Prime (3 * 1040 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1040 ∧ Nat.Prime (1040 + a * (1040 - a)) :=
  ⟨41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (he : Even 1041) (h1 : ¬ Nat.Prime (2 * 1041 - 1)) (h2 : ¬ Nat.Prime (3 * 1041 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1041 ∧ Nat.Prime (1041 + a * (1041 - a)) :=
  absurd he (by decide)
private theorem exists_1042 (he : Even 1042) (h1 : ¬ Nat.Prime (2 * 1042 - 1)) (h2 : ¬ Nat.Prime (3 * 1042 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1042 ∧ Nat.Prime (1042 + a * (1042 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1043 (he : Even 1043) (h1 : ¬ Nat.Prime (2 * 1043 - 1)) (h2 : ¬ Nat.Prime (3 * 1043 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1043 ∧ Nat.Prime (1043 + a * (1043 - a)) :=
  absurd he (by decide)
private theorem exists_1044 (he : Even 1044) (h1 : ¬ Nat.Prime (2 * 1044 - 1)) (h2 : ¬ Nat.Prime (3 * 1044 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1044 ∧ Nat.Prime (1044 + a * (1044 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1045 (he : Even 1045) (h1 : ¬ Nat.Prime (2 * 1045 - 1)) (h2 : ¬ Nat.Prime (3 * 1045 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1045 ∧ Nat.Prime (1045 + a * (1045 - a)) :=
  absurd he (by decide)
private theorem exists_1046 (he : Even 1046) (h1 : ¬ Nat.Prime (2 * 1046 - 1)) (h2 : ¬ Nat.Prime (3 * 1046 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1046 ∧ Nat.Prime (1046 + a * (1046 - a)) :=
  ⟨17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : Even 1047) (h1 : ¬ Nat.Prime (2 * 1047 - 1)) (h2 : ¬ Nat.Prime (3 * 1047 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1047 ∧ Nat.Prime (1047 + a * (1047 - a)) :=
  absurd he (by decide)
private theorem exists_1048 (he : Even 1048) (h1 : ¬ Nat.Prime (2 * 1048 - 1)) (h2 : ¬ Nat.Prime (3 * 1048 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1048 ∧ Nat.Prime (1048 + a * (1048 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : Even 1049) (h1 : ¬ Nat.Prime (2 * 1049 - 1)) (h2 : ¬ Nat.Prime (3 * 1049 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1049 ∧ Nat.Prime (1049 + a * (1049 - a)) :=
  absurd he (by decide)
private theorem exists_1050 (he : Even 1050) (h1 : ¬ Nat.Prime (2 * 1050 - 1)) (h2 : ¬ Nat.Prime (3 * 1050 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1050 ∧ Nat.Prime (1050 + a * (1050 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1051 (he : Even 1051) (h1 : ¬ Nat.Prime (2 * 1051 - 1)) (h2 : ¬ Nat.Prime (3 * 1051 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1051 ∧ Nat.Prime (1051 + a * (1051 - a)) :=
  absurd he (by decide)
private theorem exists_1052 (he : Even 1052) (h1 : ¬ Nat.Prime (2 * 1052 - 1)) (h2 : ¬ Nat.Prime (3 * 1052 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1052 ∧ Nat.Prime (1052 + a * (1052 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : Even 1053) (h1 : ¬ Nat.Prime (2 * 1053 - 1)) (h2 : ¬ Nat.Prime (3 * 1053 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1053 ∧ Nat.Prime (1053 + a * (1053 - a)) :=
  absurd he (by decide)
private theorem exists_1054 (he : Even 1054) (h1 : ¬ Nat.Prime (2 * 1054 - 1)) (h2 : ¬ Nat.Prime (3 * 1054 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1054 ∧ Nat.Prime (1054 + a * (1054 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : Even 1055) (h1 : ¬ Nat.Prime (2 * 1055 - 1)) (h2 : ¬ Nat.Prime (3 * 1055 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1055 ∧ Nat.Prime (1055 + a * (1055 - a)) :=
  absurd he (by decide)
private theorem exists_1056 (he : Even 1056) (h1 : ¬ Nat.Prime (2 * 1056 - 1)) (h2 : ¬ Nat.Prime (3 * 1056 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1056 ∧ Nat.Prime (1056 + a * (1056 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1057 (he : Even 1057) (h1 : ¬ Nat.Prime (2 * 1057 - 1)) (h2 : ¬ Nat.Prime (3 * 1057 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1057 ∧ Nat.Prime (1057 + a * (1057 - a)) :=
  absurd he (by decide)
private theorem exists_1058 (he : Even 1058) (h1 : ¬ Nat.Prime (2 * 1058 - 1)) (h2 : ¬ Nat.Prime (3 * 1058 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1058 ∧ Nat.Prime (1058 + a * (1058 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : Even 1059) (h1 : ¬ Nat.Prime (2 * 1059 - 1)) (h2 : ¬ Nat.Prime (3 * 1059 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1059 ∧ Nat.Prime (1059 + a * (1059 - a)) :=
  absurd he (by decide)
private theorem exists_1060 (he : Even 1060) (h1 : ¬ Nat.Prime (2 * 1060 - 1)) (h2 : ¬ Nat.Prime (3 * 1060 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1060 ∧ Nat.Prime (1060 + a * (1060 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : Even 1061) (h1 : ¬ Nat.Prime (2 * 1061 - 1)) (h2 : ¬ Nat.Prime (3 * 1061 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1061 ∧ Nat.Prime (1061 + a * (1061 - a)) :=
  absurd he (by decide)
private theorem exists_1062 (he : Even 1062) (h1 : ¬ Nat.Prime (2 * 1062 - 1)) (h2 : ¬ Nat.Prime (3 * 1062 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1062 ∧ Nat.Prime (1062 + a * (1062 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : Even 1063) (h1 : ¬ Nat.Prime (2 * 1063 - 1)) (h2 : ¬ Nat.Prime (3 * 1063 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1063 ∧ Nat.Prime (1063 + a * (1063 - a)) :=
  absurd he (by decide)
private theorem exists_1064 (he : Even 1064) (h1 : ¬ Nat.Prime (2 * 1064 - 1)) (h2 : ¬ Nat.Prime (3 * 1064 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1064 ∧ Nat.Prime (1064 + a * (1064 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (he : Even 1065) (h1 : ¬ Nat.Prime (2 * 1065 - 1)) (h2 : ¬ Nat.Prime (3 * 1065 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1065 ∧ Nat.Prime (1065 + a * (1065 - a)) :=
  absurd he (by decide)
private theorem exists_1066 (he : Even 1066) (h1 : ¬ Nat.Prime (2 * 1066 - 1)) (h2 : ¬ Nat.Prime (3 * 1066 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1066 ∧ Nat.Prime (1066 + a * (1066 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1067 (he : Even 1067) (h1 : ¬ Nat.Prime (2 * 1067 - 1)) (h2 : ¬ Nat.Prime (3 * 1067 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1067 ∧ Nat.Prime (1067 + a * (1067 - a)) :=
  absurd he (by decide)
private theorem exists_1068 (he : Even 1068) (h1 : ¬ Nat.Prime (2 * 1068 - 1)) (h2 : ¬ Nat.Prime (3 * 1068 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1068 ∧ Nat.Prime (1068 + a * (1068 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (he : Even 1069) (h1 : ¬ Nat.Prime (2 * 1069 - 1)) (h2 : ¬ Nat.Prime (3 * 1069 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1069 ∧ Nat.Prime (1069 + a * (1069 - a)) :=
  absurd he (by decide)
private theorem exists_1070 (he : Even 1070) (h1 : ¬ Nat.Prime (2 * 1070 - 1)) (h2 : ¬ Nat.Prime (3 * 1070 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1070 ∧ Nat.Prime (1070 + a * (1070 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (he : Even 1071) (h1 : ¬ Nat.Prime (2 * 1071 - 1)) (h2 : ¬ Nat.Prime (3 * 1071 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1071 ∧ Nat.Prime (1071 + a * (1071 - a)) :=
  absurd he (by decide)
private theorem exists_1072 (he : Even 1072) (h1 : ¬ Nat.Prime (2 * 1072 - 1)) (h2 : ¬ Nat.Prime (3 * 1072 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1072 ∧ Nat.Prime (1072 + a * (1072 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1073 (he : Even 1073) (h1 : ¬ Nat.Prime (2 * 1073 - 1)) (h2 : ¬ Nat.Prime (3 * 1073 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1073 ∧ Nat.Prime (1073 + a * (1073 - a)) :=
  absurd he (by decide)
private theorem exists_1074 (he : Even 1074) (h1 : ¬ Nat.Prime (2 * 1074 - 1)) (h2 : ¬ Nat.Prime (3 * 1074 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1074 ∧ Nat.Prime (1074 + a * (1074 - a)) :=
  ⟨7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : Even 1075) (h1 : ¬ Nat.Prime (2 * 1075 - 1)) (h2 : ¬ Nat.Prime (3 * 1075 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1075 ∧ Nat.Prime (1075 + a * (1075 - a)) :=
  absurd he (by decide)
private theorem exists_1076 (he : Even 1076) (h1 : ¬ Nat.Prime (2 * 1076 - 1)) (h2 : ¬ Nat.Prime (3 * 1076 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1076 ∧ Nat.Prime (1076 + a * (1076 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (he : Even 1077) (h1 : ¬ Nat.Prime (2 * 1077 - 1)) (h2 : ¬ Nat.Prime (3 * 1077 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1077 ∧ Nat.Prime (1077 + a * (1077 - a)) :=
  absurd he (by decide)
private theorem exists_1078 (he : Even 1078) (h1 : ¬ Nat.Prime (2 * 1078 - 1)) (h2 : ¬ Nat.Prime (3 * 1078 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1078 ∧ Nat.Prime (1078 + a * (1078 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : Even 1079) (h1 : ¬ Nat.Prime (2 * 1079 - 1)) (h2 : ¬ Nat.Prime (3 * 1079 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1079 ∧ Nat.Prime (1079 + a * (1079 - a)) :=
  absurd he (by decide)
private theorem exists_1080 (he : Even 1080) (h1 : ¬ Nat.Prime (2 * 1080 - 1)) (h2 : ¬ Nat.Prime (3 * 1080 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1080 ∧ Nat.Prime (1080 + a * (1080 - a)) :=
  ⟨13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (he : Even 1081) (h1 : ¬ Nat.Prime (2 * 1081 - 1)) (h2 : ¬ Nat.Prime (3 * 1081 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1081 ∧ Nat.Prime (1081 + a * (1081 - a)) :=
  absurd he (by decide)
private theorem exists_1082 (he : Even 1082) (h1 : ¬ Nat.Prime (2 * 1082 - 1)) (h2 : ¬ Nat.Prime (3 * 1082 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1082 ∧ Nat.Prime (1082 + a * (1082 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : Even 1083) (h1 : ¬ Nat.Prime (2 * 1083 - 1)) (h2 : ¬ Nat.Prime (3 * 1083 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1083 ∧ Nat.Prime (1083 + a * (1083 - a)) :=
  absurd he (by decide)
private theorem exists_1084 (he : Even 1084) (h1 : ¬ Nat.Prime (2 * 1084 - 1)) (h2 : ¬ Nat.Prime (3 * 1084 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1084 ∧ Nat.Prime (1084 + a * (1084 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : Even 1085) (h1 : ¬ Nat.Prime (2 * 1085 - 1)) (h2 : ¬ Nat.Prime (3 * 1085 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1085 ∧ Nat.Prime (1085 + a * (1085 - a)) :=
  absurd he (by decide)
private theorem exists_1086 (he : Even 1086) (h1 : ¬ Nat.Prime (2 * 1086 - 1)) (h2 : ¬ Nat.Prime (3 * 1086 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1086 ∧ Nat.Prime (1086 + a * (1086 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : Even 1087) (h1 : ¬ Nat.Prime (2 * 1087 - 1)) (h2 : ¬ Nat.Prime (3 * 1087 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1087 ∧ Nat.Prime (1087 + a * (1087 - a)) :=
  absurd he (by decide)
private theorem exists_1088 (he : Even 1088) (h1 : ¬ Nat.Prime (2 * 1088 - 1)) (h2 : ¬ Nat.Prime (3 * 1088 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1088 ∧ Nat.Prime (1088 + a * (1088 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : Even 1089) (h1 : ¬ Nat.Prime (2 * 1089 - 1)) (h2 : ¬ Nat.Prime (3 * 1089 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1089 ∧ Nat.Prime (1089 + a * (1089 - a)) :=
  absurd he (by decide)
private theorem exists_1090 (he : Even 1090) (h1 : ¬ Nat.Prime (2 * 1090 - 1)) (h2 : ¬ Nat.Prime (3 * 1090 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1090 ∧ Nat.Prime (1090 + a * (1090 - a)) :=
  absurd (by norm_num) h1
private theorem exists_1091 (he : Even 1091) (h1 : ¬ Nat.Prime (2 * 1091 - 1)) (h2 : ¬ Nat.Prime (3 * 1091 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1091 ∧ Nat.Prime (1091 + a * (1091 - a)) :=
  absurd he (by decide)
private theorem exists_1092 (he : Even 1092) (h1 : ¬ Nat.Prime (2 * 1092 - 1)) (h2 : ¬ Nat.Prime (3 * 1092 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1092 ∧ Nat.Prime (1092 + a * (1092 - a)) :=
  ⟨11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : Even 1093) (h1 : ¬ Nat.Prime (2 * 1093 - 1)) (h2 : ¬ Nat.Prime (3 * 1093 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1093 ∧ Nat.Prime (1093 + a * (1093 - a)) :=
  absurd he (by decide)
private theorem exists_1094 (he : Even 1094) (h1 : ¬ Nat.Prime (2 * 1094 - 1)) (h2 : ¬ Nat.Prime (3 * 1094 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1094 ∧ Nat.Prime (1094 + a * (1094 - a)) :=
  ⟨9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : Even 1095) (h1 : ¬ Nat.Prime (2 * 1095 - 1)) (h2 : ¬ Nat.Prime (3 * 1095 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1095 ∧ Nat.Prime (1095 + a * (1095 - a)) :=
  absurd he (by decide)
private theorem exists_1096 (he : Even 1096) (h1 : ¬ Nat.Prime (2 * 1096 - 1)) (h2 : ¬ Nat.Prime (3 * 1096 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1096 ∧ Nat.Prime (1096 + a * (1096 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : Even 1097) (h1 : ¬ Nat.Prime (2 * 1097 - 1)) (h2 : ¬ Nat.Prime (3 * 1097 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1097 ∧ Nat.Prime (1097 + a * (1097 - a)) :=
  absurd he (by decide)
private theorem exists_1098 (he : Even 1098) (h1 : ¬ Nat.Prime (2 * 1098 - 1)) (h2 : ¬ Nat.Prime (3 * 1098 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1098 ∧ Nat.Prime (1098 + a * (1098 - a)) :=
  ⟨5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : Even 1099) (h1 : ¬ Nat.Prime (2 * 1099 - 1)) (h2 : ¬ Nat.Prime (3 * 1099 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1099 ∧ Nat.Prime (1099 + a * (1099 - a)) :=
  absurd he (by decide)
private theorem exists_1100 (he : Even 1100) (h1 : ¬ Nat.Prime (2 * 1100 - 1)) (h2 : ¬ Nat.Prime (3 * 1100 - 4)) : ∃ a : ℕ, 3 ≤ a ∧ 2 * a < 1100 ∧ Nat.Prime (1100 + a * (1100 - a)) :=
  ⟨3, by norm_num, by norm_num, by norm_num⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_951 h0 h1 h2
  · exact exists_952 h0 h1 h2
  · exact exists_953 h0 h1 h2
  · exact exists_954 h0 h1 h2
  · exact exists_955 h0 h1 h2
  · exact exists_956 h0 h1 h2
  · exact exists_957 h0 h1 h2
  · exact exists_958 h0 h1 h2
  · exact exists_959 h0 h1 h2
  · exact exists_960 h0 h1 h2
  · exact exists_961 h0 h1 h2
  · exact exists_962 h0 h1 h2
  · exact exists_963 h0 h1 h2
  · exact exists_964 h0 h1 h2
  · exact exists_965 h0 h1 h2
  · exact exists_966 h0 h1 h2
  · exact exists_967 h0 h1 h2
  · exact exists_968 h0 h1 h2
  · exact exists_969 h0 h1 h2
  · exact exists_970 h0 h1 h2
  · exact exists_971 h0 h1 h2
  · exact exists_972 h0 h1 h2
  · exact exists_973 h0 h1 h2
  · exact exists_974 h0 h1 h2
  · exact exists_975 h0 h1 h2
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_976 h0 h1 h2
  · exact exists_977 h0 h1 h2
  · exact exists_978 h0 h1 h2
  · exact exists_979 h0 h1 h2
  · exact exists_980 h0 h1 h2
  · exact exists_981 h0 h1 h2
  · exact exists_982 h0 h1 h2
  · exact exists_983 h0 h1 h2
  · exact exists_984 h0 h1 h2
  · exact exists_985 h0 h1 h2
  · exact exists_986 h0 h1 h2
  · exact exists_987 h0 h1 h2
  · exact exists_988 h0 h1 h2
  · exact exists_989 h0 h1 h2
  · exact exists_990 h0 h1 h2
  · exact exists_991 h0 h1 h2
  · exact exists_992 h0 h1 h2
  · exact exists_993 h0 h1 h2
  · exact exists_994 h0 h1 h2
  · exact exists_995 h0 h1 h2
  · exact exists_996 h0 h1 h2
  · exact exists_997 h0 h1 h2
  · exact exists_998 h0 h1 h2
  · exact exists_999 h0 h1 h2
  · exact exists_1000 h0 h1 h2
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1001 h0 h1 h2
  · exact exists_1002 h0 h1 h2
  · exact exists_1003 h0 h1 h2
  · exact exists_1004 h0 h1 h2
  · exact exists_1005 h0 h1 h2
  · exact exists_1006 h0 h1 h2
  · exact exists_1007 h0 h1 h2
  · exact exists_1008 h0 h1 h2
  · exact exists_1009 h0 h1 h2
  · exact exists_1010 h0 h1 h2
  · exact exists_1011 h0 h1 h2
  · exact exists_1012 h0 h1 h2
  · exact exists_1013 h0 h1 h2
  · exact exists_1014 h0 h1 h2
  · exact exists_1015 h0 h1 h2
  · exact exists_1016 h0 h1 h2
  · exact exists_1017 h0 h1 h2
  · exact exists_1018 h0 h1 h2
  · exact exists_1019 h0 h1 h2
  · exact exists_1020 h0 h1 h2
  · exact exists_1021 h0 h1 h2
  · exact exists_1022 h0 h1 h2
  · exact exists_1023 h0 h1 h2
  · exact exists_1024 h0 h1 h2
  · exact exists_1025 h0 h1 h2
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1026 h0 h1 h2
  · exact exists_1027 h0 h1 h2
  · exact exists_1028 h0 h1 h2
  · exact exists_1029 h0 h1 h2
  · exact exists_1030 h0 h1 h2
  · exact exists_1031 h0 h1 h2
  · exact exists_1032 h0 h1 h2
  · exact exists_1033 h0 h1 h2
  · exact exists_1034 h0 h1 h2
  · exact exists_1035 h0 h1 h2
  · exact exists_1036 h0 h1 h2
  · exact exists_1037 h0 h1 h2
  · exact exists_1038 h0 h1 h2
  · exact exists_1039 h0 h1 h2
  · exact exists_1040 h0 h1 h2
  · exact exists_1041 h0 h1 h2
  · exact exists_1042 h0 h1 h2
  · exact exists_1043 h0 h1 h2
  · exact exists_1044 h0 h1 h2
  · exact exists_1045 h0 h1 h2
  · exact exists_1046 h0 h1 h2
  · exact exists_1047 h0 h1 h2
  · exact exists_1048 h0 h1 h2
  · exact exists_1049 h0 h1 h2
  · exact exists_1050 h0 h1 h2
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1051 h0 h1 h2
  · exact exists_1052 h0 h1 h2
  · exact exists_1053 h0 h1 h2
  · exact exists_1054 h0 h1 h2
  · exact exists_1055 h0 h1 h2
  · exact exists_1056 h0 h1 h2
  · exact exists_1057 h0 h1 h2
  · exact exists_1058 h0 h1 h2
  · exact exists_1059 h0 h1 h2
  · exact exists_1060 h0 h1 h2
  · exact exists_1061 h0 h1 h2
  · exact exists_1062 h0 h1 h2
  · exact exists_1063 h0 h1 h2
  · exact exists_1064 h0 h1 h2
  · exact exists_1065 h0 h1 h2
  · exact exists_1066 h0 h1 h2
  · exact exists_1067 h0 h1 h2
  · exact exists_1068 h0 h1 h2
  · exact exists_1069 h0 h1 h2
  · exact exists_1070 h0 h1 h2
  · exact exists_1071 h0 h1 h2
  · exact exists_1072 h0 h1 h2
  · exact exists_1073 h0 h1 h2
  · exact exists_1074 h0 h1 h2
  · exact exists_1075 h0 h1 h2
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  interval_cases n
  · exact exists_1076 h0 h1 h2
  · exact exists_1077 h0 h1 h2
  · exact exists_1078 h0 h1 h2
  · exact exists_1079 h0 h1 h2
  · exact exists_1080 h0 h1 h2
  · exact exists_1081 h0 h1 h2
  · exact exists_1082 h0 h1 h2
  · exact exists_1083 h0 h1 h2
  · exact exists_1084 h0 h1 h2
  · exact exists_1085 h0 h1 h2
  · exact exists_1086 h0 h1 h2
  · exact exists_1087 h0 h1 h2
  · exact exists_1088 h0 h1 h2
  · exact exists_1089 h0 h1 h2
  · exact exists_1090 h0 h1 h2
  · exact exists_1091 h0 h1 h2
  · exact exists_1092 h0 h1 h2
  · exact exists_1093 h0 h1 h2
  · exact exists_1094 h0 h1 h2
  · exact exists_1095 h0 h1 h2
  · exact exists_1096 h0 h1 h2
  · exact exists_1097 h0 h1 h2
  · exact exists_1098 h0 h1 h2
  · exact exists_1099 h0 h1 h2
  · exact exists_1100 h0 h1 h2

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : Even n) (h1 : ¬ Nat.Prime (2 * n - 1)) (h2 : ¬ Nat.Prime (3 * n - 4)) :
    ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a)) := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0 h1 h2
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1 h2
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1 h2
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0 h1 h2
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0 h1 h2
  exact block_1076_1100 n h1076 hN h0 h1 h2

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

def H2 : Prop := ∀ n : ℕ, 1100 < n → Even n → ¬ Nat.Prime (2 * n - 1) → ¬ Nat.Prime (3 * n - 4) → ∃ a : ℕ, 3 ≤ a ∧ 2 * a < n ∧ Nat.Prime (n + a * (n - a))

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1 h2
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0 h1 h2

theorem main : H1 → H2 → OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1 a2
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0 a1 a2
  · exact h2 n (by omega) a0 a1 a2

end OMA.R_oeis_a401145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

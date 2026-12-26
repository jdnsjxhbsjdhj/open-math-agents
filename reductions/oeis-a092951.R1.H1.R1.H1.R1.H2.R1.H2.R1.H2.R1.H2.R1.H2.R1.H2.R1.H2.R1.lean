import OMAReductions.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a092951.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (he : 951 % 2 = 0) (hc : ¬ Nat.Prime (2 * 951 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 951 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 951 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_952 (he : 952 % 2 = 0) (hc : ¬ Nat.Prime (2 * 952 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 952 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 952 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (he : 953 % 2 = 0) (hc : ¬ Nat.Prime (2 * 953 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 953 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 953 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_954 (he : 954 % 2 = 0) (hc : ¬ Nat.Prime (2 * 954 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 954 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 954 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (he : 955 % 2 = 0) (hc : ¬ Nat.Prime (2 * 955 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 955 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 955 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_956 (he : 956 % 2 = 0) (hc : ¬ Nat.Prime (2 * 956 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 956 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 956 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_957 (he : 957 % 2 = 0) (hc : ¬ Nat.Prime (2 * 957 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 957 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 957 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_958 (he : 958 % 2 = 0) (hc : ¬ Nat.Prime (2 * 958 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 958 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 958 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (he : 959 % 2 = 0) (hc : ¬ Nat.Prime (2 * 959 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 959 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 959 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_960 (he : 960 % 2 = 0) (hc : ¬ Nat.Prime (2 * 960 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 960 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 960 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (he : 961 % 2 = 0) (hc : ¬ Nat.Prime (2 * 961 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 961 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 961 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_962 (he : 962 % 2 = 0) (hc : ¬ Nat.Prime (2 * 962 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 962 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 962 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (he : 963 % 2 = 0) (hc : ¬ Nat.Prime (2 * 963 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 963 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 963 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_964 (he : 964 % 2 = 0) (hc : ¬ Nat.Prime (2 * 964 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 964 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 964 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (he : 965 % 2 = 0) (hc : ¬ Nat.Prime (2 * 965 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 965 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 965 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_966 (he : 966 % 2 = 0) (hc : ¬ Nat.Prime (2 * 966 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 966 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 966 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_967 (he : 967 % 2 = 0) (hc : ¬ Nat.Prime (2 * 967 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 967 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 967 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_968 (he : 968 % 2 = 0) (hc : ¬ Nat.Prime (2 * 968 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 968 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 968 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (he : 969 % 2 = 0) (hc : ¬ Nat.Prime (2 * 969 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 969 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 969 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_970 (he : 970 % 2 = 0) (hc : ¬ Nat.Prime (2 * 970 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 970 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 970 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (he : 971 % 2 = 0) (hc : ¬ Nat.Prime (2 * 971 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 971 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 971 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_972 (he : 972 % 2 = 0) (hc : ¬ Nat.Prime (2 * 972 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 972 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 972 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_973 (he : 973 % 2 = 0) (hc : ¬ Nat.Prime (2 * 973 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 973 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 973 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_974 (he : 974 % 2 = 0) (hc : ¬ Nat.Prime (2 * 974 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 974 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 974 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_975 (he : 975 % 2 = 0) (hc : ¬ Nat.Prime (2 * 975 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 975 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 975 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_976 (he : 976 % 2 = 0) (hc : ¬ Nat.Prime (2 * 976 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 976 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 976 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (he : 977 % 2 = 0) (hc : ¬ Nat.Prime (2 * 977 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 977 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 977 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_978 (he : 978 % 2 = 0) (hc : ¬ Nat.Prime (2 * 978 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 978 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 978 + k ^ 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (he : 979 % 2 = 0) (hc : ¬ Nat.Prime (2 * 979 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 979 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 979 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_980 (he : 980 % 2 = 0) (hc : ¬ Nat.Prime (2 * 980 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 980 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 980 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (he : 981 % 2 = 0) (hc : ¬ Nat.Prime (2 * 981 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 981 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 981 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_982 (he : 982 % 2 = 0) (hc : ¬ Nat.Prime (2 * 982 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 982 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 982 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (he : 983 % 2 = 0) (hc : ¬ Nat.Prime (2 * 983 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 983 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 983 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_984 (he : 984 % 2 = 0) (hc : ¬ Nat.Prime (2 * 984 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 984 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 984 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (he : 985 % 2 = 0) (hc : ¬ Nat.Prime (2 * 985 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 985 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 985 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_986 (he : 986 % 2 = 0) (hc : ¬ Nat.Prime (2 * 986 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 986 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 986 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_987 (he : 987 % 2 = 0) (hc : ¬ Nat.Prime (2 * 987 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 987 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 987 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_988 (he : 988 % 2 = 0) (hc : ¬ Nat.Prime (2 * 988 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 988 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 988 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (he : 989 % 2 = 0) (hc : ¬ Nat.Prime (2 * 989 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 989 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 989 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_990 (he : 990 % 2 = 0) (hc : ¬ Nat.Prime (2 * 990 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 990 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 990 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (he : 991 % 2 = 0) (hc : ¬ Nat.Prime (2 * 991 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 991 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 991 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_992 (he : 992 % 2 = 0) (hc : ¬ Nat.Prime (2 * 992 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 992 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 992 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (he : 993 % 2 = 0) (hc : ¬ Nat.Prime (2 * 993 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 993 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 993 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_994 (he : 994 % 2 = 0) (hc : ¬ Nat.Prime (2 * 994 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 994 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 994 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (he : 995 % 2 = 0) (hc : ¬ Nat.Prime (2 * 995 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 995 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 995 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_996 (he : 996 % 2 = 0) (hc : ¬ Nat.Prime (2 * 996 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 996 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 996 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_997 (he : 997 % 2 = 0) (hc : ¬ Nat.Prime (2 * 997 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 997 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 997 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_998 (he : 998 % 2 = 0) (hc : ¬ Nat.Prime (2 * 998 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 998 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 998 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_999 (he : 999 % 2 = 0) (hc : ¬ Nat.Prime (2 * 999 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 999 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 999 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1000 (he : 1000 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1000 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1000 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1000 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (he : 1001 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1001 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1001 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1001 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1002 (he : 1002 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1002 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1002 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1002 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (he : 1003 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1003 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1003 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1003 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1004 (he : 1004 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1004 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1004 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1004 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (he : 1005 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1005 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1005 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1005 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1006 (he : 1006 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1006 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1006 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1006 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (he : 1007 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1007 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1007 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1007 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1008 (he : 1008 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1008 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1008 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1008 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1009 (he : 1009 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1009 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1009 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1009 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1010 (he : 1010 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1010 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1010 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1010 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (he : 1011 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1011 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1011 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1011 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1012 (he : 1012 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1012 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1012 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1012 + k ^ 2) :=
  ⟨27, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (he : 1013 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1013 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1013 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1013 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1014 (he : 1014 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1014 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1014 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1014 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1015 (he : 1015 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1015 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1015 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1015 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1016 (he : 1016 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1016 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1016 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1016 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (he : 1017 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1017 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1017 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1017 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1018 (he : 1018 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1018 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1018 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1018 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (he : 1019 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1019 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1019 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1019 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1020 (he : 1020 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1020 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1020 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1020 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (he : 1021 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1021 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1021 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1021 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1022 (he : 1022 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1022 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1022 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1022 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (he : 1023 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1023 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1023 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1023 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1024 (he : 1024 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1024 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1024 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1024 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (he : 1025 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1025 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1025 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1025 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1026 (he : 1026 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1026 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1026 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1026 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1027 (he : 1027 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1027 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1027 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1027 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1028 (he : 1028 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1028 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1028 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1028 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (he : 1029 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1029 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1029 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1029 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1030 (he : 1030 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1030 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1030 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1030 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (he : 1031 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1031 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1031 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1031 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1032 (he : 1032 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1032 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1032 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1032 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1033 (he : 1033 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1033 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1033 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1033 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1034 (he : 1034 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1034 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1034 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1034 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1035 (he : 1035 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1035 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1035 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1035 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1036 (he : 1036 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1036 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1036 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1036 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (he : 1037 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1037 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1037 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1037 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1038 (he : 1038 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1038 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1038 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1038 + k ^ 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (he : 1039 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1039 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1039 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1039 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1040 (he : 1040 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1040 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1040 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1040 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1041 (he : 1041 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1041 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1041 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1041 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1042 (he : 1042 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1042 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1042 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1042 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (he : 1043 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1043 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1043 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1043 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1044 (he : 1044 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1044 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1044 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1044 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1045 (he : 1045 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1045 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1045 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1045 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1046 (he : 1046 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1046 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1046 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1046 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (he : 1047 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1047 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1047 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1047 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1048 (he : 1048 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1048 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1048 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1048 + k ^ 2) :=
  ⟨39, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (he : 1049 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1049 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1049 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1049 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1050 (he : 1050 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1050 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1050 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1050 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (he : 1051 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1051 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1051 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1051 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1052 (he : 1052 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1052 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1052 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1052 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (he : 1053 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1053 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1053 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1053 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1054 (he : 1054 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1054 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1054 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1054 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (he : 1055 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1055 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1055 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1055 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1056 (he : 1056 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1056 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1056 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1056 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1057 (he : 1057 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1057 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1057 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1057 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1058 (he : 1058 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1058 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1058 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1058 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (he : 1059 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1059 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1059 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1059 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1060 (he : 1060 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1060 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1060 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1060 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (he : 1061 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1061 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1061 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1061 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1062 (he : 1062 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1062 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1062 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1062 + k ^ 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1063 (he : 1063 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1063 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1063 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1063 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1064 (he : 1064 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1064 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1064 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1064 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1065 (he : 1065 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1065 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1065 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1065 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1066 (he : 1066 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1066 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1066 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1066 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (he : 1067 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1067 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1067 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1067 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1068 (he : 1068 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1068 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1068 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1068 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1069 (he : 1069 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1069 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1069 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1069 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1070 (he : 1070 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1070 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1070 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1070 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1071 (he : 1071 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1071 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1071 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1071 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1072 (he : 1072 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1072 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1072 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1072 + k ^ 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (he : 1073 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1073 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1073 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1073 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1074 (he : 1074 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1074 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1074 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1074 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 (he : 1075 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1075 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1075 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1075 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1076 (he : 1076 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1076 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1076 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1076 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1077 (he : 1077 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1077 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1077 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1077 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1078 (he : 1078 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1078 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1078 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1078 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (he : 1079 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1079 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1079 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1079 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1080 (he : 1080 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1080 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1080 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1080 + k ^ 2) :=
  by exact absurd (by norm_num) hc
private theorem exists_1081 (he : 1081 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1081 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1081 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1081 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1082 (he : 1082 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1082 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1082 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1082 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (he : 1083 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1083 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1083 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1083 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1084 (he : 1084 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1084 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1084 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1084 + k ^ 2) :=
  ⟨15, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (he : 1085 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1085 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1085 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1085 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1086 (he : 1086 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1086 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1086 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1086 + k ^ 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (he : 1087 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1087 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1087 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1087 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1088 (he : 1088 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1088 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1088 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1088 + k ^ 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (he : 1089 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1089 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1089 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1089 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1090 (he : 1090 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1090 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1090 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1090 + k ^ 2) :=
  ⟨21, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (he : 1091 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1091 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1091 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1091 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1092 (he : 1092 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1092 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1092 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1092 + k ^ 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (he : 1093 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1093 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1093 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1093 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1094 (he : 1094 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1094 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1094 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1094 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (he : 1095 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1095 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1095 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1095 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1096 (he : 1096 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1096 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1096 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1096 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (he : 1097 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1097 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1097 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1097 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1098 (he : 1098 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1098 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1098 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1098 + k ^ 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (he : 1099 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1099 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1099 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1099 + k ^ 2) :=
  absurd he (by decide)
private theorem exists_1100 (he : 1100 % 2 = 0) (hc : ¬ Nat.Prime (2 * 1100 + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ 1100 ∧ k % 2 = 1 ∧ Nat.Prime (2 * 1100 + k ^ 2) :=
  ⟨9, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : n % 2 = 0) (h1 : ¬ Nat.Prime (2 * n + 1)) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2) := by
  rcases Nat.lt_or_ge n 976 with h976 | h976
  · exact block_951_975 n hlo (Nat.lt_succ_iff.mp h976) h0 h1
  rcases Nat.lt_or_ge n 1001 with h1001 | h1001
  · exact block_976_1000 n h976 (Nat.lt_succ_iff.mp h1001) h0 h1
  rcases Nat.lt_or_ge n 1026 with h1026 | h1026
  · exact block_1001_1025 n h1001 (Nat.lt_succ_iff.mp h1026) h0 h1
  rcases Nat.lt_or_ge n 1051 with h1051 | h1051
  · exact block_1026_1050 n h1026 (Nat.lt_succ_iff.mp h1051) h0 h1
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n h1051 (Nat.lt_succ_iff.mp h1076) h0 h1
  exact block_1076_1100 n h1076 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

def H2 : Prop := ∀ n : ℕ, 1100 < n → n % 2 = 0 → ¬ Nat.Prime (2 * n + 1) → ∃ k, 1 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ Nat.Prime (2 * n + k ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a092951_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

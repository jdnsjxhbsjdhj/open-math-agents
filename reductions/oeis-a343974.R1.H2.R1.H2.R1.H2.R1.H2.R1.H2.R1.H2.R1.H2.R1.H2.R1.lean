import OMAReductions.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343974.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1100 (cases in [951, 1100]). -/

namespace OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_951 (hnp : ¬ (6 * 951 + 7).Prime) :
    ∃ a b : ℕ, a + b = 951 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 951, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_952 (hnp : ¬ (6 * 952 + 7).Prime) :
    ∃ a b : ℕ, a + b = 952 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 952, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_953 (hnp : ¬ (6 * 953 + 7).Prime) :
    ∃ a b : ℕ, a + b = 953 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 952, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_954 (hnp : ¬ (6 * 954 + 7).Prime) :
    ∃ a b : ℕ, a + b = 954 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 952, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_955 (hnp : ¬ (6 * 955 + 7).Prime) :
    ∃ a b : ℕ, a + b = 955 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_956 (hnp : ¬ (6 * 956 + 7).Prime) :
    ∃ a b : ℕ, a + b = 956 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_957 (hnp : ¬ (6 * 957 + 7).Prime) :
    ∃ a b : ℕ, a + b = 957 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_958 (hnp : ¬ (6 * 958 + 7).Prime) :
    ∃ a b : ℕ, a + b = 958 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 956, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_959 (hnp : ¬ (6 * 959 + 7).Prime) :
    ∃ a b : ℕ, a + b = 959 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 948, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_960 (hnp : ¬ (6 * 960 + 7).Prime) :
    ∃ a b : ℕ, a + b = 960 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 956, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_961 (hnp : ¬ (6 * 961 + 7).Prime) :
    ∃ a b : ℕ, a + b = 961 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 952, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_962 (hnp : ¬ (6 * 962 + 7).Prime) :
    ∃ a b : ℕ, a + b = 962 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_963 (hnp : ¬ (6 * 963 + 7).Prime) :
    ∃ a b : ℕ, a + b = 963 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_964 (hnp : ¬ (6 * 964 + 7).Prime) :
    ∃ a b : ℕ, a + b = 964 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_965 (hnp : ¬ (6 * 965 + 7).Prime) :
    ∃ a b : ℕ, a + b = 965 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 963, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_966 (hnp : ¬ (6 * 966 + 7).Prime) :
    ∃ a b : ℕ, a + b = 966 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 966, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_967 (hnp : ¬ (6 * 967 + 7).Prime) :
    ∃ a b : ℕ, a + b = 967 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_968 (hnp : ¬ (6 * 968 + 7).Prime) :
    ∃ a b : ℕ, a + b = 968 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 968, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hnp : ¬ (6 * 969 + 7).Prime) :
    ∃ a b : ℕ, a + b = 969 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_970 (hnp : ¬ (6 * 970 + 7).Prime) :
    ∃ a b : ℕ, a + b = 970 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_971 (hnp : ¬ (6 * 971 + 7).Prime) :
    ∃ a b : ℕ, a + b = 971 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 967, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_972 (hnp : ¬ (6 * 972 + 7).Prime) :
    ∃ a b : ℕ, a + b = 972 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_973 (hnp : ¬ (6 * 973 + 7).Prime) :
    ∃ a b : ℕ, a + b = 973 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 973, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_974 (hnp : ¬ (6 * 974 + 7).Prime) :
    ∃ a b : ℕ, a + b = 974 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_975 (hnp : ¬ (6 * 975 + 7).Prime) :
    ∃ a b : ℕ, a + b = 975 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_976 (hnp : ¬ (6 * 976 + 7).Prime) :
    ∃ a b : ℕ, a + b = 976 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 976, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hnp : ¬ (6 * 977 + 7).Prime) :
    ∃ a b : ℕ, a + b = 977 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_978 (hnp : ¬ (6 * 978 + 7).Prime) :
    ∃ a b : ℕ, a + b = 978 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 977, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_979 (hnp : ¬ (6 * 979 + 7).Prime) :
    ∃ a b : ℕ, a + b = 979 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_980 (hnp : ¬ (6 * 980 + 7).Prime) :
    ∃ a b : ℕ, a + b = 980 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hnp : ¬ (6 * 981 + 7).Prime) :
    ∃ a b : ℕ, a + b = 981 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 979, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_982 (hnp : ¬ (6 * 982 + 7).Prime) :
    ∃ a b : ℕ, a + b = 982 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 982, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hnp : ¬ (6 * 983 + 7).Prime) :
    ∃ a b : ℕ, a + b = 983 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_984 (hnp : ¬ (6 * 984 + 7).Prime) :
    ∃ a b : ℕ, a + b = 984 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_985 (hnp : ¬ (6 * 985 + 7).Prime) :
    ∃ a b : ℕ, a + b = 985 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_986 (hnp : ¬ (6 * 986 + 7).Prime) :
    ∃ a b : ℕ, a + b = 986 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_987 (hnp : ¬ (6 * 987 + 7).Prime) :
    ∃ a b : ℕ, a + b = 987 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_988 (hnp : ¬ (6 * 988 + 7).Prime) :
    ∃ a b : ℕ, a + b = 988 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 987, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hnp : ¬ (6 * 989 + 7).Prime) :
    ∃ a b : ℕ, a + b = 989 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_990 (hnp : ¬ (6 * 990 + 7).Prime) :
    ∃ a b : ℕ, a + b = 990 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_991 (hnp : ¬ (6 * 991 + 7).Prime) :
    ∃ a b : ℕ, a + b = 991 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_992 (hnp : ¬ (6 * 992 + 7).Prime) :
    ∃ a b : ℕ, a + b = 992 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hnp : ¬ (6 * 993 + 7).Prime) :
    ∃ a b : ℕ, a + b = 993 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_994 (hnp : ¬ (6 * 994 + 7).Prime) :
    ∃ a b : ℕ, a + b = 994 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hnp : ¬ (6 * 995 + 7).Prime) :
    ∃ a b : ℕ, a + b = 995 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 989, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_996 (hnp : ¬ (6 * 996 + 7).Prime) :
    ∃ a b : ℕ, a + b = 996 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 996, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_997 (hnp : ¬ (6 * 997 + 7).Prime) :
    ∃ a b : ℕ, a + b = 997 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_998 (hnp : ¬ (6 * 998 + 7).Prime) :
    ∃ a b : ℕ, a + b = 998 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hnp : ¬ (6 * 999 + 7).Prime) :
    ∃ a b : ℕ, a + b = 999 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 997, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1000 (hnp : ¬ (6 * 1000 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1000 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1001 (hnp : ¬ (6 * 1001 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1001 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1002 (hnp : ¬ (6 * 1002 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1002 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1003 (hnp : ¬ (6 * 1003 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1003 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1001, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1004 (hnp : ¬ (6 * 1004 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1004 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1004, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hnp : ¬ (6 * 1005 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1005 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1006 (hnp : ¬ (6 * 1006 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1006 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1007 (hnp : ¬ (6 * 1007 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1007 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1008 (hnp : ¬ (6 * 1008 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1008 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1008, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1009 (hnp : ¬ (6 * 1009 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1009 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1008, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1010 (hnp : ¬ (6 * 1010 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1010 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1011 (hnp : ¬ (6 * 1011 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1011 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1012 (hnp : ¬ (6 * 1012 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1012 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1013 (hnp : ¬ (6 * 1013 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1013 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1007, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1014 (hnp : ¬ (6 * 1014 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1014 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1015 (hnp : ¬ (6 * 1015 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1015 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1016 (hnp : ¬ (6 * 1016 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1016 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1016, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hnp : ¬ (6 * 1017 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1017 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1016, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1018 (hnp : ¬ (6 * 1018 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1018 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1018, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hnp : ¬ (6 * 1019 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1019 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1020 (hnp : ¬ (6 * 1020 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1020 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1018, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1021 (hnp : ¬ (6 * 1021 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1021 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1022 (hnp : ¬ (6 * 1022 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1022 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1021, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hnp : ¬ (6 * 1023 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1023 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1024 (hnp : ¬ (6 * 1024 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1024 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1025 (hnp : ¬ (6 * 1025 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1025 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1026 (hnp : ¬ (6 * 1026 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1026 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1027 (hnp : ¬ (6 * 1027 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1027 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1023, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1028 (hnp : ¬ (6 * 1028 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1028 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1028, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hnp : ¬ (6 * 1029 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1029 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1028, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1030 (hnp : ¬ (6 * 1030 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1030 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1028, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hnp : ¬ (6 * 1031 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1031 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 1014, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1032 (hnp : ¬ (6 * 1032 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1032 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1033 (hnp : ¬ (6 * 1033 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1033 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1034 (hnp : ¬ (6 * 1034 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1034 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1035 (hnp : ¬ (6 * 1035 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1035 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1036 (hnp : ¬ (6 * 1036 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1036 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1036, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hnp : ¬ (6 * 1037 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1037 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1038 (hnp : ¬ (6 * 1038 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1038 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1036, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1039 (hnp : ¬ (6 * 1039 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1039 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1033, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1040 (hnp : ¬ (6 * 1040 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1040 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1041 (hnp : ¬ (6 * 1041 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1041 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1032, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1042 (hnp : ¬ (6 * 1042 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1042 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1042, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hnp : ¬ (6 * 1043 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1043 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1044 (hnp : ¬ (6 * 1044 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1044 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1045 (hnp : ¬ (6 * 1045 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1045 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1046 (hnp : ¬ (6 * 1046 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1046 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1044, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hnp : ¬ (6 * 1047 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1047 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1048 (hnp : ¬ (6 * 1048 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1048 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1047, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hnp : ¬ (6 * 1049 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1049 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1050 (hnp : ¬ (6 * 1050 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1050 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1049, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1051 (hnp : ¬ (6 * 1051 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1051 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1051, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1052 (hnp : ¬ (6 * 1052 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1052 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1052, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hnp : ¬ (6 * 1053 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1053 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1054 (hnp : ¬ (6 * 1054 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1054 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1054, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hnp : ¬ (6 * 1055 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1055 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1056 (hnp : ¬ (6 * 1056 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1056 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1057 (hnp : ¬ (6 * 1057 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1057 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1053, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1058 (hnp : ¬ (6 * 1058 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1058 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1058, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hnp : ¬ (6 * 1059 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1059 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1060 (hnp : ¬ (6 * 1060 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1060 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1061 (hnp : ¬ (6 * 1061 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1061 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1062 (hnp : ¬ (6 * 1062 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1062 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1063 (hnp : ¬ (6 * 1063 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1063 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1059, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1064 (hnp : ¬ (6 * 1064 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1064 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hnp : ¬ (6 * 1065 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1065 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1066 (hnp : ¬ (6 * 1066 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1066 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hnp : ¬ (6 * 1067 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1067 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1058, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1068 (hnp : ¬ (6 * 1068 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1068 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1069 (hnp : ¬ (6 * 1069 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1069 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1070 (hnp : ¬ (6 * 1070 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1070 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1071 (hnp : ¬ (6 * 1071 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1071 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨17, 1054, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 (hnp : ¬ (6 * 1072 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1072 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨29, 1043, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hnp : ¬ (6 * 1073 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1073 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨9, 1064, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 (hnp : ¬ (6 * 1074 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1074 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1075 (hnp : ¬ (6 * 1075 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1075 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1074, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 (hnp : ¬ (6 * 1076 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1076 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1074, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hnp : ¬ (6 * 1077 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1077 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1078 (hnp : ¬ (6 * 1078 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1078 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hnp : ¬ (6 * 1079 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1079 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1080 (hnp : ¬ (6 * 1080 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1080 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 (hnp : ¬ (6 * 1081 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1081 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 (hnp : ¬ (6 * 1082 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1082 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hnp : ¬ (6 * 1083 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1083 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 (hnp : ¬ (6 * 1084 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1084 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨6, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hnp : ¬ (6 * 1085 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1085 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨4, 1081, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 (hnp : ¬ (6 * 1086 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1086 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1086, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 (hnp : ¬ (6 * 1087 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1087 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1088 (hnp : ¬ (6 * 1088 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1088 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1086, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hnp : ¬ (6 * 1089 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1089 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨11, 1078, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 (hnp : ¬ (6 * 1090 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1090 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1091 (hnp : ¬ (6 * 1091 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1091 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1092 (hnp : ¬ (6 * 1092 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1092 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1091, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 (hnp : ¬ (6 * 1093 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1093 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1093, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 (hnp : ¬ (6 * 1094 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1094 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1095 (hnp : ¬ (6 * 1095 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1095 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp
private theorem exists_1096 (hnp : ¬ (6 * 1096 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1096 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hnp : ¬ (6 * 1097 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1097 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨1, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 (hnp : ¬ (6 * 1098 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1098 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨2, 1096, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 (hnp : ¬ (6 * 1099 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1099 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  ⟨0, 1099, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 (hnp : ¬ (6 * 1100 + 7).Prime) :
    ∃ a b : ℕ, a + b = 1100 ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime :=
  absurd (by norm_num) hnp

private theorem block_951_975 (n : ℕ) (hlo : 951 ≤ n) (hhi : n ≤ 975) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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
private theorem block_976_1000 (n : ℕ) (hlo : 976 ≤ n) (hhi : n ≤ 1000) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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
private theorem block_1001_1025 (n : ℕ) (hlo : 1001 ≤ n) (hhi : n ≤ 1025) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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
private theorem block_1026_1050 (n : ℕ) (hlo : 1026 ≤ n) (hhi : n ≤ 1050) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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
private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 951 ≤ n) (hN : n ≤ 1100) (h0 : ¬ (6 * n + 7).Prime) :
    ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 950 < n → n ≤ 1100 → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

def H2 : Prop := ∀ n : ℕ, 1100 < n → ¬ (6 * n + 7).Prime → ∃ a b : ℕ, a + b = n ∧ (6 * a + 5).Prime ∧ (6 * a + 7).Prime ∧ (6 * b + 5).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 951 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1100
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a343974_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

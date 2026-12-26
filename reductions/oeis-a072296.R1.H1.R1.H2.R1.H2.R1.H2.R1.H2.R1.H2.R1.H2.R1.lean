import OMAReductions.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a072296.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1110 (cases in [961, 1110]). -/

namespace OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_961 (hm : (961 % 6 = 2 ∨ 961 % 6 = 4)) (_h1 : ¬ (961 / 2).Prime) (_h2 : ¬ (961 - 3).Prime) (_h3 : ¬ (961 - 5).Prime) (_h4 : ¬ (961 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 961 :=
  absurd hm (by decide)
private theorem exists_962 (hm : (962 % 6 = 2 ∨ 962 % 6 = 4)) (_h1 : ¬ (962 / 2).Prime) (_h2 : ¬ (962 - 3).Prime) (_h3 : ¬ (962 - 5).Prime) (_h4 : ¬ (962 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 962 :=
  ⟨43, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_963 (hm : (963 % 6 = 2 ∨ 963 % 6 = 4)) (_h1 : ¬ (963 / 2).Prime) (_h2 : ¬ (963 - 3).Prime) (_h3 : ¬ (963 - 5).Prime) (_h4 : ¬ (963 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 963 :=
  absurd hm (by decide)
private theorem exists_964 (hm : (964 % 6 = 2 ∨ 964 % 6 = 4)) (_h1 : ¬ (964 / 2).Prime) (_h2 : ¬ (964 - 3).Prime) (_h3 : ¬ (964 - 5).Prime) (_h4 : ¬ (964 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 964 :=
  ⟨11, 953, by norm_num, by norm_num, by norm_num⟩
private theorem exists_965 (hm : (965 % 6 = 2 ∨ 965 % 6 = 4)) (_h1 : ¬ (965 / 2).Prime) (_h2 : ¬ (965 - 3).Prime) (_h3 : ¬ (965 - 5).Prime) (_h4 : ¬ (965 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 965 :=
  absurd hm (by decide)
private theorem exists_966 (hm : (966 % 6 = 2 ∨ 966 % 6 = 4)) (_h1 : ¬ (966 / 2).Prime) (_h2 : ¬ (966 - 3).Prime) (_h3 : ¬ (966 - 5).Prime) (_h4 : ¬ (966 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 966 :=
  absurd hm (by decide)
private theorem exists_967 (hm : (967 % 6 = 2 ∨ 967 % 6 = 4)) (_h1 : ¬ (967 / 2).Prime) (_h2 : ¬ (967 - 3).Prime) (_h3 : ¬ (967 - 5).Prime) (_h4 : ¬ (967 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 967 :=
  absurd hm (by decide)
private theorem exists_968 (hm : (968 % 6 = 2 ∨ 968 % 6 = 4)) (_h1 : ¬ (968 / 2).Prime) (_h2 : ¬ (968 - 3).Prime) (_h3 : ¬ (968 - 5).Prime) (_h4 : ¬ (968 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 968 :=
  ⟨31, 937, by norm_num, by norm_num, by norm_num⟩
private theorem exists_969 (hm : (969 % 6 = 2 ∨ 969 % 6 = 4)) (_h1 : ¬ (969 / 2).Prime) (_h2 : ¬ (969 - 3).Prime) (_h3 : ¬ (969 - 5).Prime) (_h4 : ¬ (969 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 969 :=
  absurd hm (by decide)
private theorem exists_970 (hm : (970 % 6 = 2 ∨ 970 % 6 = 4)) (_h1 : ¬ (970 / 2).Prime) (_h2 : ¬ (970 - 3).Prime) (_h3 : ¬ (970 - 5).Prime) (_h4 : ¬ (970 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 970 :=
  ⟨3, 967, by norm_num, by norm_num, by norm_num⟩
private theorem exists_971 (hm : (971 % 6 = 2 ∨ 971 % 6 = 4)) (_h1 : ¬ (971 / 2).Prime) (_h2 : ¬ (971 - 3).Prime) (_h3 : ¬ (971 - 5).Prime) (_h4 : ¬ (971 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 971 :=
  absurd hm (by decide)
private theorem exists_972 (hm : (972 % 6 = 2 ∨ 972 % 6 = 4)) (_h1 : ¬ (972 / 2).Prime) (_h2 : ¬ (972 - 3).Prime) (_h3 : ¬ (972 - 5).Prime) (_h4 : ¬ (972 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 972 :=
  absurd hm (by decide)
private theorem exists_973 (hm : (973 % 6 = 2 ∨ 973 % 6 = 4)) (_h1 : ¬ (973 / 2).Prime) (_h2 : ¬ (973 - 3).Prime) (_h3 : ¬ (973 - 5).Prime) (_h4 : ¬ (973 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 973 :=
  absurd hm (by decide)
private theorem exists_974 (hm : (974 % 6 = 2 ∨ 974 % 6 = 4)) (_h1 : ¬ (974 / 2).Prime) (_h2 : ¬ (974 - 3).Prime) (_h3 : ¬ (974 - 5).Prime) (_h4 : ¬ (974 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 974 :=
  ⟨3, 971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_975 (hm : (975 % 6 = 2 ∨ 975 % 6 = 4)) (_h1 : ¬ (975 / 2).Prime) (_h2 : ¬ (975 - 3).Prime) (_h3 : ¬ (975 - 5).Prime) (_h4 : ¬ (975 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 975 :=
  absurd hm (by decide)
private theorem exists_976 (hm : (976 % 6 = 2 ∨ 976 % 6 = 4)) (_h1 : ¬ (976 / 2).Prime) (_h2 : ¬ (976 - 3).Prime) (_h3 : ¬ (976 - 5).Prime) (_h4 : ¬ (976 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 976 :=
  ⟨5, 971, by norm_num, by norm_num, by norm_num⟩
private theorem exists_977 (hm : (977 % 6 = 2 ∨ 977 % 6 = 4)) (_h1 : ¬ (977 / 2).Prime) (_h2 : ¬ (977 - 3).Prime) (_h3 : ¬ (977 - 5).Prime) (_h4 : ¬ (977 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 977 :=
  absurd hm (by decide)
private theorem exists_978 (hm : (978 % 6 = 2 ∨ 978 % 6 = 4)) (_h1 : ¬ (978 / 2).Prime) (_h2 : ¬ (978 - 3).Prime) (_h3 : ¬ (978 - 5).Prime) (_h4 : ¬ (978 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 978 :=
  absurd hm (by decide)
private theorem exists_979 (hm : (979 % 6 = 2 ∨ 979 % 6 = 4)) (_h1 : ¬ (979 / 2).Prime) (_h2 : ¬ (979 - 3).Prime) (_h3 : ¬ (979 - 5).Prime) (_h4 : ¬ (979 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 979 :=
  absurd hm (by decide)
private theorem exists_980 (hm : (980 % 6 = 2 ∨ 980 % 6 = 4)) (_h1 : ¬ (980 / 2).Prime) (_h2 : ¬ (980 - 3).Prime) (_h3 : ¬ (980 - 5).Prime) (_h4 : ¬ (980 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 980 :=
  ⟨3, 977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_981 (hm : (981 % 6 = 2 ∨ 981 % 6 = 4)) (_h1 : ¬ (981 / 2).Prime) (_h2 : ¬ (981 - 3).Prime) (_h3 : ¬ (981 - 5).Prime) (_h4 : ¬ (981 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 981 :=
  absurd hm (by decide)
private theorem exists_982 (hm : (982 % 6 = 2 ∨ 982 % 6 = 4)) (_h1 : ¬ (982 / 2).Prime) (_h2 : ¬ (982 - 3).Prime) (_h3 : ¬ (982 - 5).Prime) (_h4 : ¬ (982 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 982 :=
  ⟨5, 977, by norm_num, by norm_num, by norm_num⟩
private theorem exists_983 (hm : (983 % 6 = 2 ∨ 983 % 6 = 4)) (_h1 : ¬ (983 / 2).Prime) (_h2 : ¬ (983 - 3).Prime) (_h3 : ¬ (983 - 5).Prime) (_h4 : ¬ (983 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 983 :=
  absurd hm (by decide)
private theorem exists_984 (hm : (984 % 6 = 2 ∨ 984 % 6 = 4)) (_h1 : ¬ (984 / 2).Prime) (_h2 : ¬ (984 - 3).Prime) (_h3 : ¬ (984 - 5).Prime) (_h4 : ¬ (984 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 984 :=
  absurd hm (by decide)
private theorem exists_985 (hm : (985 % 6 = 2 ∨ 985 % 6 = 4)) (_h1 : ¬ (985 / 2).Prime) (_h2 : ¬ (985 - 3).Prime) (_h3 : ¬ (985 - 5).Prime) (_h4 : ¬ (985 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 985 :=
  absurd hm (by decide)
private theorem exists_986 (hm : (986 % 6 = 2 ∨ 986 % 6 = 4)) (_h1 : ¬ (986 / 2).Prime) (_h2 : ¬ (986 - 3).Prime) (_h3 : ¬ (986 - 5).Prime) (_h4 : ¬ (986 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 986 :=
  ⟨3, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_987 (hm : (987 % 6 = 2 ∨ 987 % 6 = 4)) (_h1 : ¬ (987 / 2).Prime) (_h2 : ¬ (987 - 3).Prime) (_h3 : ¬ (987 - 5).Prime) (_h4 : ¬ (987 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 987 :=
  absurd hm (by decide)
private theorem exists_988 (hm : (988 % 6 = 2 ∨ 988 % 6 = 4)) (_h1 : ¬ (988 / 2).Prime) (_h2 : ¬ (988 - 3).Prime) (_h3 : ¬ (988 - 5).Prime) (_h4 : ¬ (988 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 988 :=
  ⟨5, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_989 (hm : (989 % 6 = 2 ∨ 989 % 6 = 4)) (_h1 : ¬ (989 / 2).Prime) (_h2 : ¬ (989 - 3).Prime) (_h3 : ¬ (989 - 5).Prime) (_h4 : ¬ (989 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 989 :=
  absurd hm (by decide)
private theorem exists_990 (hm : (990 % 6 = 2 ∨ 990 % 6 = 4)) (_h1 : ¬ (990 / 2).Prime) (_h2 : ¬ (990 - 3).Prime) (_h3 : ¬ (990 - 5).Prime) (_h4 : ¬ (990 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 990 :=
  absurd hm (by decide)
private theorem exists_991 (hm : (991 % 6 = 2 ∨ 991 % 6 = 4)) (_h1 : ¬ (991 / 2).Prime) (_h2 : ¬ (991 - 3).Prime) (_h3 : ¬ (991 - 5).Prime) (_h4 : ¬ (991 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 991 :=
  absurd hm (by decide)
private theorem exists_992 (hm : (992 % 6 = 2 ∨ 992 % 6 = 4)) (_h1 : ¬ (992 / 2).Prime) (_h2 : ¬ (992 - 3).Prime) (_h3 : ¬ (992 - 5).Prime) (_h4 : ¬ (992 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 992 :=
  ⟨73, 919, by norm_num, by norm_num, by norm_num⟩
private theorem exists_993 (hm : (993 % 6 = 2 ∨ 993 % 6 = 4)) (_h1 : ¬ (993 / 2).Prime) (_h2 : ¬ (993 - 3).Prime) (_h3 : ¬ (993 - 5).Prime) (_h4 : ¬ (993 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 993 :=
  absurd hm (by decide)
private theorem exists_994 (hm : (994 % 6 = 2 ∨ 994 % 6 = 4)) (_h1 : ¬ (994 / 2).Prime) (_h2 : ¬ (994 - 3).Prime) (_h3 : ¬ (994 - 5).Prime) (_h4 : ¬ (994 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 994 :=
  ⟨3, 991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_995 (hm : (995 % 6 = 2 ∨ 995 % 6 = 4)) (_h1 : ¬ (995 / 2).Prime) (_h2 : ¬ (995 - 3).Prime) (_h3 : ¬ (995 - 5).Prime) (_h4 : ¬ (995 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 995 :=
  absurd hm (by decide)
private theorem exists_996 (hm : (996 % 6 = 2 ∨ 996 % 6 = 4)) (_h1 : ¬ (996 / 2).Prime) (_h2 : ¬ (996 - 3).Prime) (_h3 : ¬ (996 - 5).Prime) (_h4 : ¬ (996 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 996 :=
  absurd hm (by decide)
private theorem exists_997 (hm : (997 % 6 = 2 ∨ 997 % 6 = 4)) (_h1 : ¬ (997 / 2).Prime) (_h2 : ¬ (997 - 3).Prime) (_h3 : ¬ (997 - 5).Prime) (_h4 : ¬ (997 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 997 :=
  absurd hm (by decide)
private theorem exists_998 (hm : (998 % 6 = 2 ∨ 998 % 6 = 4)) (_h1 : ¬ (998 / 2).Prime) (_h2 : ¬ (998 - 3).Prime) (_h3 : ¬ (998 - 5).Prime) (_h4 : ¬ (998 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 998 :=
  ⟨7, 991, by norm_num, by norm_num, by norm_num⟩
private theorem exists_999 (hm : (999 % 6 = 2 ∨ 999 % 6 = 4)) (_h1 : ¬ (999 / 2).Prime) (_h2 : ¬ (999 - 3).Prime) (_h3 : ¬ (999 - 5).Prime) (_h4 : ¬ (999 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 999 :=
  absurd hm (by decide)
private theorem exists_1000 (hm : (1000 % 6 = 2 ∨ 1000 % 6 = 4)) (_h1 : ¬ (1000 / 2).Prime) (_h2 : ¬ (1000 - 3).Prime) (_h3 : ¬ (1000 - 5).Prime) (_h4 : ¬ (1000 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1000 :=
  ⟨3, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1001 (hm : (1001 % 6 = 2 ∨ 1001 % 6 = 4)) (_h1 : ¬ (1001 / 2).Prime) (_h2 : ¬ (1001 - 3).Prime) (_h3 : ¬ (1001 - 5).Prime) (_h4 : ¬ (1001 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1001 :=
  absurd hm (by decide)
private theorem exists_1002 (hm : (1002 % 6 = 2 ∨ 1002 % 6 = 4)) (_h1 : ¬ (1002 / 2).Prime) (_h2 : ¬ (1002 - 3).Prime) (_h3 : ¬ (1002 - 5).Prime) (_h4 : ¬ (1002 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1002 :=
  absurd hm (by decide)
private theorem exists_1003 (hm : (1003 % 6 = 2 ∨ 1003 % 6 = 4)) (_h1 : ¬ (1003 / 2).Prime) (_h2 : ¬ (1003 - 3).Prime) (_h3 : ¬ (1003 - 5).Prime) (_h4 : ¬ (1003 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1003 :=
  absurd hm (by decide)
private theorem exists_1004 (hm : (1004 % 6 = 2 ∨ 1004 % 6 = 4)) (_h1 : ¬ (1004 / 2).Prime) (_h2 : ¬ (1004 - 3).Prime) (_h3 : ¬ (1004 - 5).Prime) (_h4 : ¬ (1004 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1004 :=
  ⟨7, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1005 (hm : (1005 % 6 = 2 ∨ 1005 % 6 = 4)) (_h1 : ¬ (1005 / 2).Prime) (_h2 : ¬ (1005 - 3).Prime) (_h3 : ¬ (1005 - 5).Prime) (_h4 : ¬ (1005 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1005 :=
  absurd hm (by decide)
private theorem exists_1006 (hm : (1006 % 6 = 2 ∨ 1006 % 6 = 4)) (_h1 : ¬ (1006 / 2).Prime) (_h2 : ¬ (1006 - 3).Prime) (_h3 : ¬ (1006 - 5).Prime) (_h4 : ¬ (1006 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1006 :=
  ⟨23, 983, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1007 (hm : (1007 % 6 = 2 ∨ 1007 % 6 = 4)) (_h1 : ¬ (1007 / 2).Prime) (_h2 : ¬ (1007 - 3).Prime) (_h3 : ¬ (1007 - 5).Prime) (_h4 : ¬ (1007 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1007 :=
  absurd hm (by decide)
private theorem exists_1008 (hm : (1008 % 6 = 2 ∨ 1008 % 6 = 4)) (_h1 : ¬ (1008 / 2).Prime) (_h2 : ¬ (1008 - 3).Prime) (_h3 : ¬ (1008 - 5).Prime) (_h4 : ¬ (1008 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1008 :=
  absurd hm (by decide)
private theorem exists_1009 (hm : (1009 % 6 = 2 ∨ 1009 % 6 = 4)) (_h1 : ¬ (1009 / 2).Prime) (_h2 : ¬ (1009 - 3).Prime) (_h3 : ¬ (1009 - 5).Prime) (_h4 : ¬ (1009 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1009 :=
  absurd hm (by decide)
private theorem exists_1010 (hm : (1010 % 6 = 2 ∨ 1010 % 6 = 4)) (_h1 : ¬ (1010 / 2).Prime) (_h2 : ¬ (1010 - 3).Prime) (_h3 : ¬ (1010 - 5).Prime) (_h4 : ¬ (1010 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1010 :=
  ⟨13, 997, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1011 (hm : (1011 % 6 = 2 ∨ 1011 % 6 = 4)) (_h1 : ¬ (1011 / 2).Prime) (_h2 : ¬ (1011 - 3).Prime) (_h3 : ¬ (1011 - 5).Prime) (_h4 : ¬ (1011 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1011 :=
  absurd hm (by decide)
private theorem exists_1012 (hm : (1012 % 6 = 2 ∨ 1012 % 6 = 4)) (_h1 : ¬ (1012 / 2).Prime) (_h2 : ¬ (1012 - 3).Prime) (_h3 : ¬ (1012 - 5).Prime) (_h4 : ¬ (1012 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1012 :=
  ⟨3, 1009, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1013 (hm : (1013 % 6 = 2 ∨ 1013 % 6 = 4)) (_h1 : ¬ (1013 / 2).Prime) (_h2 : ¬ (1013 - 3).Prime) (_h3 : ¬ (1013 - 5).Prime) (_h4 : ¬ (1013 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1013 :=
  absurd hm (by decide)
private theorem exists_1014 (hm : (1014 % 6 = 2 ∨ 1014 % 6 = 4)) (_h1 : ¬ (1014 / 2).Prime) (_h2 : ¬ (1014 - 3).Prime) (_h3 : ¬ (1014 - 5).Prime) (_h4 : ¬ (1014 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1014 :=
  absurd hm (by decide)
private theorem exists_1015 (hm : (1015 % 6 = 2 ∨ 1015 % 6 = 4)) (_h1 : ¬ (1015 / 2).Prime) (_h2 : ¬ (1015 - 3).Prime) (_h3 : ¬ (1015 - 5).Prime) (_h4 : ¬ (1015 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1015 :=
  absurd hm (by decide)
private theorem exists_1016 (hm : (1016 % 6 = 2 ∨ 1016 % 6 = 4)) (_h1 : ¬ (1016 / 2).Prime) (_h2 : ¬ (1016 - 3).Prime) (_h3 : ¬ (1016 - 5).Prime) (_h4 : ¬ (1016 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1016 :=
  ⟨3, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1017 (hm : (1017 % 6 = 2 ∨ 1017 % 6 = 4)) (_h1 : ¬ (1017 / 2).Prime) (_h2 : ¬ (1017 - 3).Prime) (_h3 : ¬ (1017 - 5).Prime) (_h4 : ¬ (1017 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1017 :=
  absurd hm (by decide)
private theorem exists_1018 (hm : (1018 % 6 = 2 ∨ 1018 % 6 = 4)) (_h1 : ¬ (1018 / 2).Prime) (_h2 : ¬ (1018 - 3).Prime) (_h3 : ¬ (1018 - 5).Prime) (_h4 : ¬ (1018 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1018 :=
  ⟨5, 1013, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1019 (hm : (1019 % 6 = 2 ∨ 1019 % 6 = 4)) (_h1 : ¬ (1019 / 2).Prime) (_h2 : ¬ (1019 - 3).Prime) (_h3 : ¬ (1019 - 5).Prime) (_h4 : ¬ (1019 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1019 :=
  absurd hm (by decide)
private theorem exists_1020 (hm : (1020 % 6 = 2 ∨ 1020 % 6 = 4)) (_h1 : ¬ (1020 / 2).Prime) (_h2 : ¬ (1020 - 3).Prime) (_h3 : ¬ (1020 - 5).Prime) (_h4 : ¬ (1020 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1020 :=
  absurd hm (by decide)
private theorem exists_1021 (hm : (1021 % 6 = 2 ∨ 1021 % 6 = 4)) (_h1 : ¬ (1021 / 2).Prime) (_h2 : ¬ (1021 - 3).Prime) (_h3 : ¬ (1021 - 5).Prime) (_h4 : ¬ (1021 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1021 :=
  absurd hm (by decide)
private theorem exists_1022 (hm : (1022 % 6 = 2 ∨ 1022 % 6 = 4)) (_h1 : ¬ (1022 / 2).Prime) (_h2 : ¬ (1022 - 3).Prime) (_h3 : ¬ (1022 - 5).Prime) (_h4 : ¬ (1022 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1022 :=
  ⟨3, 1019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1023 (hm : (1023 % 6 = 2 ∨ 1023 % 6 = 4)) (_h1 : ¬ (1023 / 2).Prime) (_h2 : ¬ (1023 - 3).Prime) (_h3 : ¬ (1023 - 5).Prime) (_h4 : ¬ (1023 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1023 :=
  absurd hm (by decide)
private theorem exists_1024 (hm : (1024 % 6 = 2 ∨ 1024 % 6 = 4)) (_h1 : ¬ (1024 / 2).Prime) (_h2 : ¬ (1024 - 3).Prime) (_h3 : ¬ (1024 - 5).Prime) (_h4 : ¬ (1024 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1024 :=
  ⟨3, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1025 (hm : (1025 % 6 = 2 ∨ 1025 % 6 = 4)) (_h1 : ¬ (1025 / 2).Prime) (_h2 : ¬ (1025 - 3).Prime) (_h3 : ¬ (1025 - 5).Prime) (_h4 : ¬ (1025 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1025 :=
  absurd hm (by decide)
private theorem exists_1026 (hm : (1026 % 6 = 2 ∨ 1026 % 6 = 4)) (_h1 : ¬ (1026 / 2).Prime) (_h2 : ¬ (1026 - 3).Prime) (_h3 : ¬ (1026 - 5).Prime) (_h4 : ¬ (1026 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1026 :=
  absurd hm (by decide)
private theorem exists_1027 (hm : (1027 % 6 = 2 ∨ 1027 % 6 = 4)) (_h1 : ¬ (1027 / 2).Prime) (_h2 : ¬ (1027 - 3).Prime) (_h3 : ¬ (1027 - 5).Prime) (_h4 : ¬ (1027 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1027 :=
  absurd hm (by decide)
private theorem exists_1028 (hm : (1028 % 6 = 2 ∨ 1028 % 6 = 4)) (_h1 : ¬ (1028 / 2).Prime) (_h2 : ¬ (1028 - 3).Prime) (_h3 : ¬ (1028 - 5).Prime) (_h4 : ¬ (1028 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1028 :=
  ⟨7, 1021, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1029 (hm : (1029 % 6 = 2 ∨ 1029 % 6 = 4)) (_h1 : ¬ (1029 / 2).Prime) (_h2 : ¬ (1029 - 3).Prime) (_h3 : ¬ (1029 - 5).Prime) (_h4 : ¬ (1029 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1029 :=
  absurd hm (by decide)
private theorem exists_1030 (hm : (1030 % 6 = 2 ∨ 1030 % 6 = 4)) (_h1 : ¬ (1030 / 2).Prime) (_h2 : ¬ (1030 - 3).Prime) (_h3 : ¬ (1030 - 5).Prime) (_h4 : ¬ (1030 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1030 :=
  ⟨11, 1019, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1031 (hm : (1031 % 6 = 2 ∨ 1031 % 6 = 4)) (_h1 : ¬ (1031 / 2).Prime) (_h2 : ¬ (1031 - 3).Prime) (_h3 : ¬ (1031 - 5).Prime) (_h4 : ¬ (1031 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1031 :=
  absurd hm (by decide)
private theorem exists_1032 (hm : (1032 % 6 = 2 ∨ 1032 % 6 = 4)) (_h1 : ¬ (1032 / 2).Prime) (_h2 : ¬ (1032 - 3).Prime) (_h3 : ¬ (1032 - 5).Prime) (_h4 : ¬ (1032 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1032 :=
  absurd hm (by decide)
private theorem exists_1033 (hm : (1033 % 6 = 2 ∨ 1033 % 6 = 4)) (_h1 : ¬ (1033 / 2).Prime) (_h2 : ¬ (1033 - 3).Prime) (_h3 : ¬ (1033 - 5).Prime) (_h4 : ¬ (1033 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1033 :=
  absurd hm (by decide)
private theorem exists_1034 (hm : (1034 % 6 = 2 ∨ 1034 % 6 = 4)) (_h1 : ¬ (1034 / 2).Prime) (_h2 : ¬ (1034 - 3).Prime) (_h3 : ¬ (1034 - 5).Prime) (_h4 : ¬ (1034 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1034 :=
  ⟨3, 1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1035 (hm : (1035 % 6 = 2 ∨ 1035 % 6 = 4)) (_h1 : ¬ (1035 / 2).Prime) (_h2 : ¬ (1035 - 3).Prime) (_h3 : ¬ (1035 - 5).Prime) (_h4 : ¬ (1035 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1035 :=
  absurd hm (by decide)
private theorem exists_1036 (hm : (1036 % 6 = 2 ∨ 1036 % 6 = 4)) (_h1 : ¬ (1036 / 2).Prime) (_h2 : ¬ (1036 - 3).Prime) (_h3 : ¬ (1036 - 5).Prime) (_h4 : ¬ (1036 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1036 :=
  ⟨3, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1037 (hm : (1037 % 6 = 2 ∨ 1037 % 6 = 4)) (_h1 : ¬ (1037 / 2).Prime) (_h2 : ¬ (1037 - 3).Prime) (_h3 : ¬ (1037 - 5).Prime) (_h4 : ¬ (1037 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1037 :=
  absurd hm (by decide)
private theorem exists_1038 (hm : (1038 % 6 = 2 ∨ 1038 % 6 = 4)) (_h1 : ¬ (1038 / 2).Prime) (_h2 : ¬ (1038 - 3).Prime) (_h3 : ¬ (1038 - 5).Prime) (_h4 : ¬ (1038 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1038 :=
  absurd hm (by decide)
private theorem exists_1039 (hm : (1039 % 6 = 2 ∨ 1039 % 6 = 4)) (_h1 : ¬ (1039 / 2).Prime) (_h2 : ¬ (1039 - 3).Prime) (_h3 : ¬ (1039 - 5).Prime) (_h4 : ¬ (1039 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1039 :=
  absurd hm (by decide)
private theorem exists_1040 (hm : (1040 % 6 = 2 ∨ 1040 % 6 = 4)) (_h1 : ¬ (1040 / 2).Prime) (_h2 : ¬ (1040 - 3).Prime) (_h3 : ¬ (1040 - 5).Prime) (_h4 : ¬ (1040 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1040 :=
  ⟨7, 1033, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1041 (hm : (1041 % 6 = 2 ∨ 1041 % 6 = 4)) (_h1 : ¬ (1041 / 2).Prime) (_h2 : ¬ (1041 - 3).Prime) (_h3 : ¬ (1041 - 5).Prime) (_h4 : ¬ (1041 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1041 :=
  absurd hm (by decide)
private theorem exists_1042 (hm : (1042 % 6 = 2 ∨ 1042 % 6 = 4)) (_h1 : ¬ (1042 / 2).Prime) (_h2 : ¬ (1042 - 3).Prime) (_h3 : ¬ (1042 - 5).Prime) (_h4 : ¬ (1042 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1042 :=
  ⟨3, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1043 (hm : (1043 % 6 = 2 ∨ 1043 % 6 = 4)) (_h1 : ¬ (1043 / 2).Prime) (_h2 : ¬ (1043 - 3).Prime) (_h3 : ¬ (1043 - 5).Prime) (_h4 : ¬ (1043 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1043 :=
  absurd hm (by decide)
private theorem exists_1044 (hm : (1044 % 6 = 2 ∨ 1044 % 6 = 4)) (_h1 : ¬ (1044 / 2).Prime) (_h2 : ¬ (1044 - 3).Prime) (_h3 : ¬ (1044 - 5).Prime) (_h4 : ¬ (1044 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1044 :=
  absurd hm (by decide)
private theorem exists_1045 (hm : (1045 % 6 = 2 ∨ 1045 % 6 = 4)) (_h1 : ¬ (1045 / 2).Prime) (_h2 : ¬ (1045 - 3).Prime) (_h3 : ¬ (1045 - 5).Prime) (_h4 : ¬ (1045 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1045 :=
  absurd hm (by decide)
private theorem exists_1046 (hm : (1046 % 6 = 2 ∨ 1046 % 6 = 4)) (_h1 : ¬ (1046 / 2).Prime) (_h2 : ¬ (1046 - 3).Prime) (_h3 : ¬ (1046 - 5).Prime) (_h4 : ¬ (1046 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1046 :=
  ⟨7, 1039, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1047 (hm : (1047 % 6 = 2 ∨ 1047 % 6 = 4)) (_h1 : ¬ (1047 / 2).Prime) (_h2 : ¬ (1047 - 3).Prime) (_h3 : ¬ (1047 - 5).Prime) (_h4 : ¬ (1047 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1047 :=
  absurd hm (by decide)
private theorem exists_1048 (hm : (1048 % 6 = 2 ∨ 1048 % 6 = 4)) (_h1 : ¬ (1048 / 2).Prime) (_h2 : ¬ (1048 - 3).Prime) (_h3 : ¬ (1048 - 5).Prime) (_h4 : ¬ (1048 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1048 :=
  ⟨17, 1031, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1049 (hm : (1049 % 6 = 2 ∨ 1049 % 6 = 4)) (_h1 : ¬ (1049 / 2).Prime) (_h2 : ¬ (1049 - 3).Prime) (_h3 : ¬ (1049 - 5).Prime) (_h4 : ¬ (1049 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1049 :=
  absurd hm (by decide)
private theorem exists_1050 (hm : (1050 % 6 = 2 ∨ 1050 % 6 = 4)) (_h1 : ¬ (1050 / 2).Prime) (_h2 : ¬ (1050 - 3).Prime) (_h3 : ¬ (1050 - 5).Prime) (_h4 : ¬ (1050 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1050 :=
  absurd hm (by decide)
private theorem exists_1051 (hm : (1051 % 6 = 2 ∨ 1051 % 6 = 4)) (_h1 : ¬ (1051 / 2).Prime) (_h2 : ¬ (1051 - 3).Prime) (_h3 : ¬ (1051 - 5).Prime) (_h4 : ¬ (1051 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1051 :=
  absurd hm (by decide)
private theorem exists_1052 (hm : (1052 % 6 = 2 ∨ 1052 % 6 = 4)) (_h1 : ¬ (1052 / 2).Prime) (_h2 : ¬ (1052 - 3).Prime) (_h3 : ¬ (1052 - 5).Prime) (_h4 : ¬ (1052 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1052 :=
  ⟨3, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1053 (hm : (1053 % 6 = 2 ∨ 1053 % 6 = 4)) (_h1 : ¬ (1053 / 2).Prime) (_h2 : ¬ (1053 - 3).Prime) (_h3 : ¬ (1053 - 5).Prime) (_h4 : ¬ (1053 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1053 :=
  absurd hm (by decide)
private theorem exists_1054 (hm : (1054 % 6 = 2 ∨ 1054 % 6 = 4)) (_h1 : ¬ (1054 / 2).Prime) (_h2 : ¬ (1054 - 3).Prime) (_h3 : ¬ (1054 - 5).Prime) (_h4 : ¬ (1054 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1054 :=
  ⟨3, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1055 (hm : (1055 % 6 = 2 ∨ 1055 % 6 = 4)) (_h1 : ¬ (1055 / 2).Prime) (_h2 : ¬ (1055 - 3).Prime) (_h3 : ¬ (1055 - 5).Prime) (_h4 : ¬ (1055 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1055 :=
  absurd hm (by decide)
private theorem exists_1056 (hm : (1056 % 6 = 2 ∨ 1056 % 6 = 4)) (_h1 : ¬ (1056 / 2).Prime) (_h2 : ¬ (1056 - 3).Prime) (_h3 : ¬ (1056 - 5).Prime) (_h4 : ¬ (1056 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1056 :=
  absurd hm (by decide)
private theorem exists_1057 (hm : (1057 % 6 = 2 ∨ 1057 % 6 = 4)) (_h1 : ¬ (1057 / 2).Prime) (_h2 : ¬ (1057 - 3).Prime) (_h3 : ¬ (1057 - 5).Prime) (_h4 : ¬ (1057 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1057 :=
  absurd hm (by decide)
private theorem exists_1058 (hm : (1058 % 6 = 2 ∨ 1058 % 6 = 4)) (_h1 : ¬ (1058 / 2).Prime) (_h2 : ¬ (1058 - 3).Prime) (_h3 : ¬ (1058 - 5).Prime) (_h4 : ¬ (1058 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1058 :=
  ⟨7, 1051, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1059 (hm : (1059 % 6 = 2 ∨ 1059 % 6 = 4)) (_h1 : ¬ (1059 / 2).Prime) (_h2 : ¬ (1059 - 3).Prime) (_h3 : ¬ (1059 - 5).Prime) (_h4 : ¬ (1059 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1059 :=
  absurd hm (by decide)
private theorem exists_1060 (hm : (1060 % 6 = 2 ∨ 1060 % 6 = 4)) (_h1 : ¬ (1060 / 2).Prime) (_h2 : ¬ (1060 - 3).Prime) (_h3 : ¬ (1060 - 5).Prime) (_h4 : ¬ (1060 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1060 :=
  ⟨11, 1049, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1061 (hm : (1061 % 6 = 2 ∨ 1061 % 6 = 4)) (_h1 : ¬ (1061 / 2).Prime) (_h2 : ¬ (1061 - 3).Prime) (_h3 : ¬ (1061 - 5).Prime) (_h4 : ¬ (1061 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1061 :=
  absurd hm (by decide)
private theorem exists_1062 (hm : (1062 % 6 = 2 ∨ 1062 % 6 = 4)) (_h1 : ¬ (1062 / 2).Prime) (_h2 : ¬ (1062 - 3).Prime) (_h3 : ¬ (1062 - 5).Prime) (_h4 : ¬ (1062 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1062 :=
  absurd hm (by decide)
private theorem exists_1063 (hm : (1063 % 6 = 2 ∨ 1063 % 6 = 4)) (_h1 : ¬ (1063 / 2).Prime) (_h2 : ¬ (1063 - 3).Prime) (_h3 : ¬ (1063 - 5).Prime) (_h4 : ¬ (1063 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1063 :=
  absurd hm (by decide)
private theorem exists_1064 (hm : (1064 % 6 = 2 ∨ 1064 % 6 = 4)) (_h1 : ¬ (1064 / 2).Prime) (_h2 : ¬ (1064 - 3).Prime) (_h3 : ¬ (1064 - 5).Prime) (_h4 : ¬ (1064 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1064 :=
  ⟨3, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1065 (hm : (1065 % 6 = 2 ∨ 1065 % 6 = 4)) (_h1 : ¬ (1065 / 2).Prime) (_h2 : ¬ (1065 - 3).Prime) (_h3 : ¬ (1065 - 5).Prime) (_h4 : ¬ (1065 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1065 :=
  absurd hm (by decide)
private theorem exists_1066 (hm : (1066 % 6 = 2 ∨ 1066 % 6 = 4)) (_h1 : ¬ (1066 / 2).Prime) (_h2 : ¬ (1066 - 3).Prime) (_h3 : ¬ (1066 - 5).Prime) (_h4 : ¬ (1066 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1066 :=
  ⟨3, 1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1067 (hm : (1067 % 6 = 2 ∨ 1067 % 6 = 4)) (_h1 : ¬ (1067 / 2).Prime) (_h2 : ¬ (1067 - 3).Prime) (_h3 : ¬ (1067 - 5).Prime) (_h4 : ¬ (1067 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1067 :=
  absurd hm (by decide)
private theorem exists_1068 (hm : (1068 % 6 = 2 ∨ 1068 % 6 = 4)) (_h1 : ¬ (1068 / 2).Prime) (_h2 : ¬ (1068 - 3).Prime) (_h3 : ¬ (1068 - 5).Prime) (_h4 : ¬ (1068 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1068 :=
  absurd hm (by decide)
private theorem exists_1069 (hm : (1069 % 6 = 2 ∨ 1069 % 6 = 4)) (_h1 : ¬ (1069 / 2).Prime) (_h2 : ¬ (1069 - 3).Prime) (_h3 : ¬ (1069 - 5).Prime) (_h4 : ¬ (1069 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1069 :=
  absurd hm (by decide)
private theorem exists_1070 (hm : (1070 % 6 = 2 ∨ 1070 % 6 = 4)) (_h1 : ¬ (1070 / 2).Prime) (_h2 : ¬ (1070 - 3).Prime) (_h3 : ¬ (1070 - 5).Prime) (_h4 : ¬ (1070 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1070 :=
  ⟨7, 1063, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1071 (hm : (1071 % 6 = 2 ∨ 1071 % 6 = 4)) (_h1 : ¬ (1071 / 2).Prime) (_h2 : ¬ (1071 - 3).Prime) (_h3 : ¬ (1071 - 5).Prime) (_h4 : ¬ (1071 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1071 :=
  absurd hm (by decide)
private theorem exists_1072 (hm : (1072 % 6 = 2 ∨ 1072 % 6 = 4)) (_h1 : ¬ (1072 / 2).Prime) (_h2 : ¬ (1072 - 3).Prime) (_h3 : ¬ (1072 - 5).Prime) (_h4 : ¬ (1072 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1072 :=
  ⟨3, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 (hm : (1073 % 6 = 2 ∨ 1073 % 6 = 4)) (_h1 : ¬ (1073 / 2).Prime) (_h2 : ¬ (1073 - 3).Prime) (_h3 : ¬ (1073 - 5).Prime) (_h4 : ¬ (1073 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1073 :=
  absurd hm (by decide)
private theorem exists_1074 (hm : (1074 % 6 = 2 ∨ 1074 % 6 = 4)) (_h1 : ¬ (1074 / 2).Prime) (_h2 : ¬ (1074 - 3).Prime) (_h3 : ¬ (1074 - 5).Prime) (_h4 : ¬ (1074 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1074 :=
  absurd hm (by decide)
private theorem exists_1075 (hm : (1075 % 6 = 2 ∨ 1075 % 6 = 4)) (_h1 : ¬ (1075 / 2).Prime) (_h2 : ¬ (1075 - 3).Prime) (_h3 : ¬ (1075 - 5).Prime) (_h4 : ¬ (1075 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1075 :=
  absurd hm (by decide)
private theorem exists_1076 (hm : (1076 % 6 = 2 ∨ 1076 % 6 = 4)) (_h1 : ¬ (1076 / 2).Prime) (_h2 : ¬ (1076 - 3).Prime) (_h3 : ¬ (1076 - 5).Prime) (_h4 : ¬ (1076 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1076 :=
  ⟨7, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 (hm : (1077 % 6 = 2 ∨ 1077 % 6 = 4)) (_h1 : ¬ (1077 / 2).Prime) (_h2 : ¬ (1077 - 3).Prime) (_h3 : ¬ (1077 - 5).Prime) (_h4 : ¬ (1077 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1077 :=
  absurd hm (by decide)
private theorem exists_1078 (hm : (1078 % 6 = 2 ∨ 1078 % 6 = 4)) (_h1 : ¬ (1078 / 2).Prime) (_h2 : ¬ (1078 - 3).Prime) (_h3 : ¬ (1078 - 5).Prime) (_h4 : ¬ (1078 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1078 :=
  ⟨17, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 (hm : (1079 % 6 = 2 ∨ 1079 % 6 = 4)) (_h1 : ¬ (1079 / 2).Prime) (_h2 : ¬ (1079 - 3).Prime) (_h3 : ¬ (1079 - 5).Prime) (_h4 : ¬ (1079 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1079 :=
  absurd hm (by decide)
private theorem exists_1080 (hm : (1080 % 6 = 2 ∨ 1080 % 6 = 4)) (_h1 : ¬ (1080 / 2).Prime) (_h2 : ¬ (1080 - 3).Prime) (_h3 : ¬ (1080 - 5).Prime) (_h4 : ¬ (1080 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1080 :=
  absurd hm (by decide)
private theorem exists_1081 (hm : (1081 % 6 = 2 ∨ 1081 % 6 = 4)) (_h1 : ¬ (1081 / 2).Prime) (_h2 : ¬ (1081 - 3).Prime) (_h3 : ¬ (1081 - 5).Prime) (_h4 : ¬ (1081 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1081 :=
  absurd hm (by decide)
private theorem exists_1082 (hm : (1082 % 6 = 2 ∨ 1082 % 6 = 4)) (_h1 : ¬ (1082 / 2).Prime) (_h2 : ¬ (1082 - 3).Prime) (_h3 : ¬ (1082 - 5).Prime) (_h4 : ¬ (1082 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1082 :=
  ⟨13, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 (hm : (1083 % 6 = 2 ∨ 1083 % 6 = 4)) (_h1 : ¬ (1083 / 2).Prime) (_h2 : ¬ (1083 - 3).Prime) (_h3 : ¬ (1083 - 5).Prime) (_h4 : ¬ (1083 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1083 :=
  absurd hm (by decide)
private theorem exists_1084 (hm : (1084 % 6 = 2 ∨ 1084 % 6 = 4)) (_h1 : ¬ (1084 / 2).Prime) (_h2 : ¬ (1084 - 3).Prime) (_h3 : ¬ (1084 - 5).Prime) (_h4 : ¬ (1084 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1084 :=
  ⟨23, 1061, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 (hm : (1085 % 6 = 2 ∨ 1085 % 6 = 4)) (_h1 : ¬ (1085 / 2).Prime) (_h2 : ¬ (1085 - 3).Prime) (_h3 : ¬ (1085 - 5).Prime) (_h4 : ¬ (1085 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1085 :=
  absurd hm (by decide)
private theorem exists_1086 (hm : (1086 % 6 = 2 ∨ 1086 % 6 = 4)) (_h1 : ¬ (1086 / 2).Prime) (_h2 : ¬ (1086 - 3).Prime) (_h3 : ¬ (1086 - 5).Prime) (_h4 : ¬ (1086 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1086 :=
  absurd hm (by decide)
private theorem exists_1087 (hm : (1087 % 6 = 2 ∨ 1087 % 6 = 4)) (_h1 : ¬ (1087 / 2).Prime) (_h2 : ¬ (1087 - 3).Prime) (_h3 : ¬ (1087 - 5).Prime) (_h4 : ¬ (1087 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1087 :=
  absurd hm (by decide)
private theorem exists_1088 (hm : (1088 % 6 = 2 ∨ 1088 % 6 = 4)) (_h1 : ¬ (1088 / 2).Prime) (_h2 : ¬ (1088 - 3).Prime) (_h3 : ¬ (1088 - 5).Prime) (_h4 : ¬ (1088 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1088 :=
  ⟨19, 1069, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 (hm : (1089 % 6 = 2 ∨ 1089 % 6 = 4)) (_h1 : ¬ (1089 / 2).Prime) (_h2 : ¬ (1089 - 3).Prime) (_h3 : ¬ (1089 - 5).Prime) (_h4 : ¬ (1089 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1089 :=
  absurd hm (by decide)
private theorem exists_1090 (hm : (1090 % 6 = 2 ∨ 1090 % 6 = 4)) (_h1 : ¬ (1090 / 2).Prime) (_h2 : ¬ (1090 - 3).Prime) (_h3 : ¬ (1090 - 5).Prime) (_h4 : ¬ (1090 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1090 :=
  ⟨3, 1087, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 (hm : (1091 % 6 = 2 ∨ 1091 % 6 = 4)) (_h1 : ¬ (1091 / 2).Prime) (_h2 : ¬ (1091 - 3).Prime) (_h3 : ¬ (1091 - 5).Prime) (_h4 : ¬ (1091 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1091 :=
  absurd hm (by decide)
private theorem exists_1092 (hm : (1092 % 6 = 2 ∨ 1092 % 6 = 4)) (_h1 : ¬ (1092 / 2).Prime) (_h2 : ¬ (1092 - 3).Prime) (_h3 : ¬ (1092 - 5).Prime) (_h4 : ¬ (1092 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1092 :=
  absurd hm (by decide)
private theorem exists_1093 (hm : (1093 % 6 = 2 ∨ 1093 % 6 = 4)) (_h1 : ¬ (1093 / 2).Prime) (_h2 : ¬ (1093 - 3).Prime) (_h3 : ¬ (1093 - 5).Prime) (_h4 : ¬ (1093 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1093 :=
  absurd hm (by decide)
private theorem exists_1094 (hm : (1094 % 6 = 2 ∨ 1094 % 6 = 4)) (_h1 : ¬ (1094 / 2).Prime) (_h2 : ¬ (1094 - 3).Prime) (_h3 : ¬ (1094 - 5).Prime) (_h4 : ¬ (1094 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1094 :=
  ⟨3, 1091, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 (hm : (1095 % 6 = 2 ∨ 1095 % 6 = 4)) (_h1 : ¬ (1095 / 2).Prime) (_h2 : ¬ (1095 - 3).Prime) (_h3 : ¬ (1095 - 5).Prime) (_h4 : ¬ (1095 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1095 :=
  absurd hm (by decide)
private theorem exists_1096 (hm : (1096 % 6 = 2 ∨ 1096 % 6 = 4)) (_h1 : ¬ (1096 / 2).Prime) (_h2 : ¬ (1096 - 3).Prime) (_h3 : ¬ (1096 - 5).Prime) (_h4 : ¬ (1096 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1096 :=
  ⟨3, 1093, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 (hm : (1097 % 6 = 2 ∨ 1097 % 6 = 4)) (_h1 : ¬ (1097 / 2).Prime) (_h2 : ¬ (1097 - 3).Prime) (_h3 : ¬ (1097 - 5).Prime) (_h4 : ¬ (1097 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1097 :=
  absurd hm (by decide)
private theorem exists_1098 (hm : (1098 % 6 = 2 ∨ 1098 % 6 = 4)) (_h1 : ¬ (1098 / 2).Prime) (_h2 : ¬ (1098 - 3).Prime) (_h3 : ¬ (1098 - 5).Prime) (_h4 : ¬ (1098 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1098 :=
  absurd hm (by decide)
private theorem exists_1099 (hm : (1099 % 6 = 2 ∨ 1099 % 6 = 4)) (_h1 : ¬ (1099 / 2).Prime) (_h2 : ¬ (1099 - 3).Prime) (_h3 : ¬ (1099 - 5).Prime) (_h4 : ¬ (1099 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1099 :=
  absurd hm (by decide)
private theorem exists_1100 (hm : (1100 % 6 = 2 ∨ 1100 % 6 = 4)) (_h1 : ¬ (1100 / 2).Prime) (_h2 : ¬ (1100 - 3).Prime) (_h3 : ¬ (1100 - 5).Prime) (_h4 : ¬ (1100 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1100 :=
  ⟨3, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 (hm : (1101 % 6 = 2 ∨ 1101 % 6 = 4)) (_h1 : ¬ (1101 / 2).Prime) (_h2 : ¬ (1101 - 3).Prime) (_h3 : ¬ (1101 - 5).Prime) (_h4 : ¬ (1101 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1101 :=
  absurd hm (by decide)
private theorem exists_1102 (hm : (1102 % 6 = 2 ∨ 1102 % 6 = 4)) (_h1 : ¬ (1102 / 2).Prime) (_h2 : ¬ (1102 - 3).Prime) (_h3 : ¬ (1102 - 5).Prime) (_h4 : ¬ (1102 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1102 :=
  ⟨5, 1097, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (hm : (1103 % 6 = 2 ∨ 1103 % 6 = 4)) (_h1 : ¬ (1103 / 2).Prime) (_h2 : ¬ (1103 - 3).Prime) (_h3 : ¬ (1103 - 5).Prime) (_h4 : ¬ (1103 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1103 :=
  absurd hm (by decide)
private theorem exists_1104 (hm : (1104 % 6 = 2 ∨ 1104 % 6 = 4)) (_h1 : ¬ (1104 / 2).Prime) (_h2 : ¬ (1104 - 3).Prime) (_h3 : ¬ (1104 - 5).Prime) (_h4 : ¬ (1104 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1104 :=
  absurd hm (by decide)
private theorem exists_1105 (hm : (1105 % 6 = 2 ∨ 1105 % 6 = 4)) (_h1 : ¬ (1105 / 2).Prime) (_h2 : ¬ (1105 - 3).Prime) (_h3 : ¬ (1105 - 5).Prime) (_h4 : ¬ (1105 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1105 :=
  absurd hm (by decide)
private theorem exists_1106 (hm : (1106 % 6 = 2 ∨ 1106 % 6 = 4)) (_h1 : ¬ (1106 / 2).Prime) (_h2 : ¬ (1106 - 3).Prime) (_h3 : ¬ (1106 - 5).Prime) (_h4 : ¬ (1106 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1106 :=
  ⟨3, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (hm : (1107 % 6 = 2 ∨ 1107 % 6 = 4)) (_h1 : ¬ (1107 / 2).Prime) (_h2 : ¬ (1107 - 3).Prime) (_h3 : ¬ (1107 - 5).Prime) (_h4 : ¬ (1107 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1107 :=
  absurd hm (by decide)
private theorem exists_1108 (hm : (1108 % 6 = 2 ∨ 1108 % 6 = 4)) (_h1 : ¬ (1108 / 2).Prime) (_h2 : ¬ (1108 - 3).Prime) (_h3 : ¬ (1108 - 5).Prime) (_h4 : ¬ (1108 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1108 :=
  ⟨5, 1103, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (hm : (1109 % 6 = 2 ∨ 1109 % 6 = 4)) (_h1 : ¬ (1109 / 2).Prime) (_h2 : ¬ (1109 - 3).Prime) (_h3 : ¬ (1109 - 5).Prime) (_h4 : ¬ (1109 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1109 :=
  absurd hm (by decide)
private theorem exists_1110 (hm : (1110 % 6 = 2 ∨ 1110 % 6 = 4)) (_h1 : ¬ (1110 / 2).Prime) (_h2 : ¬ (1110 - 3).Prime) (_h3 : ¬ (1110 - 5).Prime) (_h4 : ¬ (1110 - 7).Prime) : ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = 1110 :=
  absurd hm (by decide)

private theorem block_961_985 (m : ℕ) (hlo : 961 ≤ m) (hhi : m ≤ 985) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_961 h0 h1 h2 h3 h4
  · exact exists_962 h0 h1 h2 h3 h4
  · exact exists_963 h0 h1 h2 h3 h4
  · exact exists_964 h0 h1 h2 h3 h4
  · exact exists_965 h0 h1 h2 h3 h4
  · exact exists_966 h0 h1 h2 h3 h4
  · exact exists_967 h0 h1 h2 h3 h4
  · exact exists_968 h0 h1 h2 h3 h4
  · exact exists_969 h0 h1 h2 h3 h4
  · exact exists_970 h0 h1 h2 h3 h4
  · exact exists_971 h0 h1 h2 h3 h4
  · exact exists_972 h0 h1 h2 h3 h4
  · exact exists_973 h0 h1 h2 h3 h4
  · exact exists_974 h0 h1 h2 h3 h4
  · exact exists_975 h0 h1 h2 h3 h4
  · exact exists_976 h0 h1 h2 h3 h4
  · exact exists_977 h0 h1 h2 h3 h4
  · exact exists_978 h0 h1 h2 h3 h4
  · exact exists_979 h0 h1 h2 h3 h4
  · exact exists_980 h0 h1 h2 h3 h4
  · exact exists_981 h0 h1 h2 h3 h4
  · exact exists_982 h0 h1 h2 h3 h4
  · exact exists_983 h0 h1 h2 h3 h4
  · exact exists_984 h0 h1 h2 h3 h4
  · exact exists_985 h0 h1 h2 h3 h4
private theorem block_986_1010 (m : ℕ) (hlo : 986 ≤ m) (hhi : m ≤ 1010) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_986 h0 h1 h2 h3 h4
  · exact exists_987 h0 h1 h2 h3 h4
  · exact exists_988 h0 h1 h2 h3 h4
  · exact exists_989 h0 h1 h2 h3 h4
  · exact exists_990 h0 h1 h2 h3 h4
  · exact exists_991 h0 h1 h2 h3 h4
  · exact exists_992 h0 h1 h2 h3 h4
  · exact exists_993 h0 h1 h2 h3 h4
  · exact exists_994 h0 h1 h2 h3 h4
  · exact exists_995 h0 h1 h2 h3 h4
  · exact exists_996 h0 h1 h2 h3 h4
  · exact exists_997 h0 h1 h2 h3 h4
  · exact exists_998 h0 h1 h2 h3 h4
  · exact exists_999 h0 h1 h2 h3 h4
  · exact exists_1000 h0 h1 h2 h3 h4
  · exact exists_1001 h0 h1 h2 h3 h4
  · exact exists_1002 h0 h1 h2 h3 h4
  · exact exists_1003 h0 h1 h2 h3 h4
  · exact exists_1004 h0 h1 h2 h3 h4
  · exact exists_1005 h0 h1 h2 h3 h4
  · exact exists_1006 h0 h1 h2 h3 h4
  · exact exists_1007 h0 h1 h2 h3 h4
  · exact exists_1008 h0 h1 h2 h3 h4
  · exact exists_1009 h0 h1 h2 h3 h4
  · exact exists_1010 h0 h1 h2 h3 h4
private theorem block_1011_1035 (m : ℕ) (hlo : 1011 ≤ m) (hhi : m ≤ 1035) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1011 h0 h1 h2 h3 h4
  · exact exists_1012 h0 h1 h2 h3 h4
  · exact exists_1013 h0 h1 h2 h3 h4
  · exact exists_1014 h0 h1 h2 h3 h4
  · exact exists_1015 h0 h1 h2 h3 h4
  · exact exists_1016 h0 h1 h2 h3 h4
  · exact exists_1017 h0 h1 h2 h3 h4
  · exact exists_1018 h0 h1 h2 h3 h4
  · exact exists_1019 h0 h1 h2 h3 h4
  · exact exists_1020 h0 h1 h2 h3 h4
  · exact exists_1021 h0 h1 h2 h3 h4
  · exact exists_1022 h0 h1 h2 h3 h4
  · exact exists_1023 h0 h1 h2 h3 h4
  · exact exists_1024 h0 h1 h2 h3 h4
  · exact exists_1025 h0 h1 h2 h3 h4
  · exact exists_1026 h0 h1 h2 h3 h4
  · exact exists_1027 h0 h1 h2 h3 h4
  · exact exists_1028 h0 h1 h2 h3 h4
  · exact exists_1029 h0 h1 h2 h3 h4
  · exact exists_1030 h0 h1 h2 h3 h4
  · exact exists_1031 h0 h1 h2 h3 h4
  · exact exists_1032 h0 h1 h2 h3 h4
  · exact exists_1033 h0 h1 h2 h3 h4
  · exact exists_1034 h0 h1 h2 h3 h4
  · exact exists_1035 h0 h1 h2 h3 h4
private theorem block_1036_1060 (m : ℕ) (hlo : 1036 ≤ m) (hhi : m ≤ 1060) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1036 h0 h1 h2 h3 h4
  · exact exists_1037 h0 h1 h2 h3 h4
  · exact exists_1038 h0 h1 h2 h3 h4
  · exact exists_1039 h0 h1 h2 h3 h4
  · exact exists_1040 h0 h1 h2 h3 h4
  · exact exists_1041 h0 h1 h2 h3 h4
  · exact exists_1042 h0 h1 h2 h3 h4
  · exact exists_1043 h0 h1 h2 h3 h4
  · exact exists_1044 h0 h1 h2 h3 h4
  · exact exists_1045 h0 h1 h2 h3 h4
  · exact exists_1046 h0 h1 h2 h3 h4
  · exact exists_1047 h0 h1 h2 h3 h4
  · exact exists_1048 h0 h1 h2 h3 h4
  · exact exists_1049 h0 h1 h2 h3 h4
  · exact exists_1050 h0 h1 h2 h3 h4
  · exact exists_1051 h0 h1 h2 h3 h4
  · exact exists_1052 h0 h1 h2 h3 h4
  · exact exists_1053 h0 h1 h2 h3 h4
  · exact exists_1054 h0 h1 h2 h3 h4
  · exact exists_1055 h0 h1 h2 h3 h4
  · exact exists_1056 h0 h1 h2 h3 h4
  · exact exists_1057 h0 h1 h2 h3 h4
  · exact exists_1058 h0 h1 h2 h3 h4
  · exact exists_1059 h0 h1 h2 h3 h4
  · exact exists_1060 h0 h1 h2 h3 h4
private theorem block_1061_1085 (m : ℕ) (hlo : 1061 ≤ m) (hhi : m ≤ 1085) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1061 h0 h1 h2 h3 h4
  · exact exists_1062 h0 h1 h2 h3 h4
  · exact exists_1063 h0 h1 h2 h3 h4
  · exact exists_1064 h0 h1 h2 h3 h4
  · exact exists_1065 h0 h1 h2 h3 h4
  · exact exists_1066 h0 h1 h2 h3 h4
  · exact exists_1067 h0 h1 h2 h3 h4
  · exact exists_1068 h0 h1 h2 h3 h4
  · exact exists_1069 h0 h1 h2 h3 h4
  · exact exists_1070 h0 h1 h2 h3 h4
  · exact exists_1071 h0 h1 h2 h3 h4
  · exact exists_1072 h0 h1 h2 h3 h4
  · exact exists_1073 h0 h1 h2 h3 h4
  · exact exists_1074 h0 h1 h2 h3 h4
  · exact exists_1075 h0 h1 h2 h3 h4
  · exact exists_1076 h0 h1 h2 h3 h4
  · exact exists_1077 h0 h1 h2 h3 h4
  · exact exists_1078 h0 h1 h2 h3 h4
  · exact exists_1079 h0 h1 h2 h3 h4
  · exact exists_1080 h0 h1 h2 h3 h4
  · exact exists_1081 h0 h1 h2 h3 h4
  · exact exists_1082 h0 h1 h2 h3 h4
  · exact exists_1083 h0 h1 h2 h3 h4
  · exact exists_1084 h0 h1 h2 h3 h4
  · exact exists_1085 h0 h1 h2 h3 h4
private theorem block_1086_1110 (m : ℕ) (hlo : 1086 ≤ m) (hhi : m ≤ 1110) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  interval_cases m
  · exact exists_1086 h0 h1 h2 h3 h4
  · exact exists_1087 h0 h1 h2 h3 h4
  · exact exists_1088 h0 h1 h2 h3 h4
  · exact exists_1089 h0 h1 h2 h3 h4
  · exact exists_1090 h0 h1 h2 h3 h4
  · exact exists_1091 h0 h1 h2 h3 h4
  · exact exists_1092 h0 h1 h2 h3 h4
  · exact exists_1093 h0 h1 h2 h3 h4
  · exact exists_1094 h0 h1 h2 h3 h4
  · exact exists_1095 h0 h1 h2 h3 h4
  · exact exists_1096 h0 h1 h2 h3 h4
  · exact exists_1097 h0 h1 h2 h3 h4
  · exact exists_1098 h0 h1 h2 h3 h4
  · exact exists_1099 h0 h1 h2 h3 h4
  · exact exists_1100 h0 h1 h2 h3 h4
  · exact exists_1101 h0 h1 h2 h3 h4
  · exact exists_1102 h0 h1 h2 h3 h4
  · exact exists_1103 h0 h1 h2 h3 h4
  · exact exists_1104 h0 h1 h2 h3 h4
  · exact exists_1105 h0 h1 h2 h3 h4
  · exact exists_1106 h0 h1 h2 h3 h4
  · exact exists_1107 h0 h1 h2 h3 h4
  · exact exists_1108 h0 h1 h2 h3 h4
  · exact exists_1109 h0 h1 h2 h3 h4
  · exact exists_1110 h0 h1 h2 h3 h4

private theorem of_range (m : ℕ) (hlo : 961 ≤ m) (hN : m ≤ 1110) (h0 : (m % 6 = 2 ∨ m % 6 = 4)) (h1 : ¬ (m / 2).Prime) (h2 : ¬ (m - 3).Prime) (h3 : ¬ (m - 5).Prime) (h4 : ¬ (m - 7).Prime) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m := by
  rcases Nat.lt_or_ge m 986 with h986 | h986
  · exact block_961_985 m hlo (Nat.lt_succ_iff.mp h986) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1011 with h1011 | h1011
  · exact block_986_1010 m h986 (Nat.lt_succ_iff.mp h1011) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1036 with h1036 | h1036
  · exact block_1011_1035 m h1011 (Nat.lt_succ_iff.mp h1036) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1061 with h1061 | h1061
  · exact block_1036_1060 m h1036 (Nat.lt_succ_iff.mp h1061) h0 h1 h2 h3 h4
  rcases Nat.lt_or_ge m 1086 with h1086 | h1086
  · exact block_1061_1085 m h1061 (Nat.lt_succ_iff.mp h1086) h0 h1 h2 h3 h4
  exact block_1086_1110 m h1086 hN h0 h1 h2 h3 h4

def H1 : Prop := ∀ m : ℕ, 960 < m → m ≤ 1110 → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

def H2 : Prop := ∀ m : ℕ, 1110 < m → (m % 6 = 2 ∨ m % 6 = 4) → ¬ (m / 2).Prime → ¬ (m - 3).Prime → ¬ (m - 5).Prime → ¬ (m - 7).Prime → ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q + r = m

theorem H1_holds : H1 := by
  intro m hlo hhi h0 h1 h2 h3 h4
  have hl : 961 ≤ m := by omega
  exact of_range m hl hhi h0 h1 h2 h3 h4

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0 a1 a2 a3 a4
  by_cases hle : m ≤ 1110
  · exact h1 m hlo hle a0 a1 a2 a3 a4
  · exact h2 m (by omega) a0 a1 a2 a3 a4

end OMA.R_oeis_a072296_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

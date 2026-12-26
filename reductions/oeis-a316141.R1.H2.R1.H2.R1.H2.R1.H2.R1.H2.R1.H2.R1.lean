import OMAReductions.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a316141

/-! Threshold split for H2 of oeis-a316141.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1051 :=
  ⟨1033, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1052 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1052 :=
  ⟨1051, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1053 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1053 :=
  ⟨1049, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1054 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1054 :=
  ⟨1051, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1055 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1055 :=
  ⟨1051, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1056 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1056 :=
  ⟨1049, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1057 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1057 :=
  ⟨1039, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1058 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1058 :=
  ⟨1051, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1059 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1059 :=
  ⟨983, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1060 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1060 :=
  ⟨1049, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1061 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1061 :=
  ⟨739, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1062 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1062 :=
  ⟨1061, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1063 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1063 :=
  ⟨1061, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1064 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1064 :=
  ⟨1063, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1065 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1065 :=
  ⟨1061, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1066 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1066 :=
  ⟨1063, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1067 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1067 :=
  ⟨1063, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1068 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1068 :=
  ⟨1061, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1069 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1069 :=
  ⟨1051, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1070 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1070 :=
  ⟨1069, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1071 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1071 :=
  ⟨1069, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1072 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1072 :=
  ⟨1069, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1073 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1073 :=
  ⟨1069, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1074 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1074 :=
  ⟨1063, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1075 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1075 :=
  ⟨1069, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1076 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1076 :=
  ⟨1069, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1077 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1077 :=
  ⟨1069, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1078 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1078 :=
  ⟨1049, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1079 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1079 :=
  ⟨1061, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1080 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1080 :=
  ⟨1069, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1081 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1081 :=
  ⟨1063, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1082 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1082 :=
  ⟨883, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1083 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1083 :=
  ⟨761, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1084 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1084 :=
  ⟨563, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1085 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1085 :=
  ⟨1009, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1086 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1086 :=
  ⟨1039, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1087 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1087 :=
  ⟨1069, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1088 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1088 :=
  ⟨1087, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1089 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1089 :=
  ⟨1013, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1090 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1090 :=
  ⟨1087, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1091 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1091 :=
  ⟨1087, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1092 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1092 :=
  ⟨1091, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1093 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1093 :=
  ⟨1091, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1094 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1094 :=
  ⟨1093, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1095 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1095 :=
  ⟨1091, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1096 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1096 :=
  ⟨1093, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1097 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1097 :=
  ⟨1093, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1098 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1098 :=
  ⟨1097, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1099 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1099 :=
  ⟨1097, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1100 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1100 :=
  ⟨1097, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1101 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1101 :=
  ⟨1097, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1102 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1102 :=
  ⟨1091, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1103 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1103 :=
  ⟨1097, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1104 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1104 :=
  ⟨1103, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1105 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1105 :=
  ⟨1087, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1106 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1106 :=
  ⟨1103, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1107 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1107 :=
  ⟨1103, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1108 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1108 :=
  ⟨1097, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1109 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1109 :=
  ⟨1091, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1110 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1110 :=
  ⟨1109, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1111 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1111 :=
  ⟨1093, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1112 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1112 :=
  ⟨1109, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1113 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1113 :=
  ⟨1109, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1114 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1114 :=
  ⟨1103, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1115 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1115 :=
  ⟨1097, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1116 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1116 :=
  ⟨1109, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1117 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1117 :=
  ⟨1109, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1118 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1118 :=
  ⟨1117, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1119 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1119 :=
  ⟨797, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1120 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1120 :=
  ⟨1117, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1121 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1121 :=
  ⟨1117, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1122 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1122 :=
  ⟨1093, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1123 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1123 :=
  ⟨1117, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1124 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1124 :=
  ⟨1123, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1125 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1125 :=
  ⟨1049, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1126 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1126 :=
  ⟨1123, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1127 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1127 :=
  ⟨1123, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1128 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1128 :=
  ⟨1117, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1129 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1129 :=
  ⟨1123, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1130 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1130 :=
  ⟨1129, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1131 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1131 :=
  ⟨809, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1132 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1132 :=
  ⟨1129, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1133 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1133 :=
  ⟨1129, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1134 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1134 :=
  ⟨1123, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1135 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1135 :=
  ⟨1117, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1136 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1136 :=
  ⟨1129, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1137 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1137 :=
  ⟨1061, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1138 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1138 :=
  ⟨1109, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1139 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1139 :=
  ⟨1063, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1140 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1140 :=
  ⟨1129, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1141 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1141 :=
  ⟨1123, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1142 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1142 :=
  ⟨1019, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1143 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1143 :=
  ⟨821, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1144 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1144 :=
  ⟨1097, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1145 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1145 :=
  ⟨1069, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1146 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1146 :=
  ⟨1117, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1147 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1147 :=
  ⟨1129, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1148 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1148 :=
  ⟨1061, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1149 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1149 :=
  ⟨827, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1150 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1150 :=
  ⟨1103, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1151 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1151 :=
  ⟨829, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1152 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1152 :=
  ⟨1151, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1153 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1153 :=
  ⟨1151, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1154 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1154 :=
  ⟨1153, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1155 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1155 :=
  ⟨1151, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1156 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1156 :=
  ⟨1153, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1157 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1157 :=
  ⟨1153, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1158 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1158 :=
  ⟨1151, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1159 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1159 :=
  ⟨1153, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1160 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1160 :=
  ⟨1153, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1161 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1161 :=
  ⟨839, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1162 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1162 :=
  ⟨1151, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1163 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1163 :=
  ⟨1087, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1164 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1164 :=
  ⟨1163, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1165 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1165 :=
  ⟨1163, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1166 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1166 :=
  ⟨1163, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1167 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1167 :=
  ⟨1163, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1168 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1168 :=
  ⟨647, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1169 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1169 :=
  ⟨1151, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1170 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1170 :=
  ⟨1163, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1171 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1171 :=
  ⟨1153, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1172 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1172 :=
  ⟨1171, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1173 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1173 :=
  ⟨1097, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1174 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1174 :=
  ⟨1171, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1175 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1175 :=
  ⟨1171, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1176 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1176 :=
  ⟨1129, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1177 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1177 :=
  ⟨1171, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1178 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1178 :=
  ⟨1171, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1179 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1179 :=
  ⟨1103, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1180 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1180 :=
  ⟨1151, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1181 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1181 :=
  ⟨1163, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1182 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1182 :=
  ⟨1181, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1183 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1183 :=
  ⟨1181, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1184 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1184 :=
  ⟨1181, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1185 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1185 :=
  ⟨1181, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1186 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1186 :=
  ⟨1063, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1187 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1187 :=
  ⟨1181, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1188 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1188 :=
  ⟨1187, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1189 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1189 :=
  ⟨1171, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1190 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1190 :=
  ⟨1187, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1191 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1191 :=
  ⟨1187, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1192 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1192 :=
  ⟨1181, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1193 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1193 :=
  ⟨1117, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1194 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1194 :=
  ⟨1193, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1195 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1195 :=
  ⟨1193, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1196 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1196 :=
  ⟨1193, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1197 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1197 :=
  ⟨1193, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1198 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1198 :=
  ⟨1187, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1199 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1199 :=
  ⟨1181, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1200 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1200 :=
  ⟨1193, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_1051
  · exact exists_1052
  · exact exists_1053
  · exact exists_1054
  · exact exists_1055
  · exact exists_1056
  · exact exists_1057
  · exact exists_1058
  · exact exists_1059
  · exact exists_1060
  · exact exists_1061
  · exact exists_1062
  · exact exists_1063
  · exact exists_1064
  · exact exists_1065
  · exact exists_1066
  · exact exists_1067
  · exact exists_1068
  · exact exists_1069
  · exact exists_1070
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_1076
  · exact exists_1077
  · exact exists_1078
  · exact exists_1079
  · exact exists_1080
  · exact exists_1081
  · exact exists_1082
  · exact exists_1083
  · exact exists_1084
  · exact exists_1085
  · exact exists_1086
  · exact exists_1087
  · exact exists_1088
  · exact exists_1089
  · exact exists_1090
  · exact exists_1091
  · exact exists_1092
  · exact exists_1093
  · exact exists_1094
  · exact exists_1095
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_1101
  · exact exists_1102
  · exact exists_1103
  · exact exists_1104
  · exact exists_1105
  · exact exists_1106
  · exact exists_1107
  · exact exists_1108
  · exact exists_1109
  · exact exists_1110
  · exact exists_1111
  · exact exists_1112
  · exact exists_1113
  · exact exists_1114
  · exact exists_1115
  · exact exists_1116
  · exact exists_1117
  · exact exists_1118
  · exact exists_1119
  · exact exists_1120
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_1126
  · exact exists_1127
  · exact exists_1128
  · exact exists_1129
  · exact exists_1130
  · exact exists_1131
  · exact exists_1132
  · exact exists_1133
  · exact exists_1134
  · exact exists_1135
  · exact exists_1136
  · exact exists_1137
  · exact exists_1138
  · exact exists_1139
  · exact exists_1140
  · exact exists_1141
  · exact exists_1142
  · exact exists_1143
  · exact exists_1144
  · exact exists_1145
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  interval_cases n
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076)
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101)
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176)
  exact block_1176_1200 n h1176 hN

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop := ∀ n : ℕ, 1200 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

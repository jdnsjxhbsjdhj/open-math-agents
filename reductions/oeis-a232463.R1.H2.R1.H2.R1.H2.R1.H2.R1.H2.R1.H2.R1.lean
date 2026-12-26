import OMAReductions.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a232463.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1200 (cases in [1051, 1200]). -/

namespace OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1051 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1051 ∧ q ≤ 1051 ∧
      1051 + Nat.primeCounting q = p + q :=
  ⟨1049, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1052 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1052 ∧ q ≤ 1052 ∧
      1052 + Nat.primeCounting q = p + q :=
  ⟨1051, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1053 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1053 ∧ q ≤ 1053 ∧
      1053 + Nat.primeCounting q = p + q :=
  ⟨1051, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1054 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1054 ∧ q ≤ 1054 ∧
      1054 + Nat.primeCounting q = p + q :=
  ⟨1051, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1055 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1055 ∧ q ≤ 1055 ∧
      1055 + Nat.primeCounting q = p + q :=
  ⟨1049, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1056 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1056 ∧ q ≤ 1056 ∧
      1056 + Nat.primeCounting q = p + q :=
  ⟨1049, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1057 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1057 ∧ q ≤ 1057 ∧
      1057 + Nat.primeCounting q = p + q :=
  ⟨1051, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1058 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1058 ∧ q ≤ 1058 ∧
      1058 + Nat.primeCounting q = p + q :=
  ⟨1051, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1059 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1059 ∧ q ≤ 1059 ∧
      1059 + Nat.primeCounting q = p + q :=
  ⟨1049, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1060 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1060 ∧ q ≤ 1060 ∧
      1060 + Nat.primeCounting q = p + q :=
  ⟨1049, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1061 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1061 ∧ q ≤ 1061 ∧
      1061 + Nat.primeCounting q = p + q :=
  ⟨1051, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1062 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1062 ∧ q ≤ 1062 ∧
      1062 + Nat.primeCounting q = p + q :=
  ⟨1061, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1063 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1063 ∧ q ≤ 1063 ∧
      1063 + Nat.primeCounting q = p + q :=
  ⟨1061, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1064 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1064 ∧ q ≤ 1064 ∧
      1064 + Nat.primeCounting q = p + q :=
  ⟨1063, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1065 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1065 ∧ q ≤ 1065 ∧
      1065 + Nat.primeCounting q = p + q :=
  ⟨1063, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1066 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1066 ∧ q ≤ 1066 ∧
      1066 + Nat.primeCounting q = p + q :=
  ⟨1063, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1067 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1067 ∧ q ≤ 1067 ∧
      1067 + Nat.primeCounting q = p + q :=
  ⟨1061, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1068 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1068 ∧ q ≤ 1068 ∧
      1068 + Nat.primeCounting q = p + q :=
  ⟨1061, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1069 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1069 ∧ q ≤ 1069 ∧
      1069 + Nat.primeCounting q = p + q :=
  ⟨1063, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1070 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1070 ∧ q ≤ 1070 ∧
      1070 + Nat.primeCounting q = p + q :=
  ⟨1069, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1071 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1071 ∧ q ≤ 1071 ∧
      1071 + Nat.primeCounting q = p + q :=
  ⟨1069, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1072 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1072 ∧ q ≤ 1072 ∧
      1072 + Nat.primeCounting q = p + q :=
  ⟨1069, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1073 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1073 ∧ q ≤ 1073 ∧
      1073 + Nat.primeCounting q = p + q :=
  ⟨1063, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1074 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1074 ∧ q ≤ 1074 ∧
      1074 + Nat.primeCounting q = p + q :=
  ⟨1063, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1075 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1075 ∧ q ≤ 1075 ∧
      1075 + Nat.primeCounting q = p + q :=
  ⟨1069, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1076 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1076 ∧ q ≤ 1076 ∧
      1076 + Nat.primeCounting q = p + q :=
  ⟨1069, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1077 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1077 ∧ q ≤ 1077 ∧
      1077 + Nat.primeCounting q = p + q :=
  ⟨1063, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1078 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1078 ∧ q ≤ 1078 ∧
      1078 + Nat.primeCounting q = p + q :=
  ⟨1049, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_1079 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1079 ∧ q ≤ 1079 ∧
      1079 + Nat.primeCounting q = p + q :=
  ⟨1069, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1080 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1080 ∧ q ≤ 1080 ∧
      1080 + Nat.primeCounting q = p + q :=
  ⟨1069, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1081 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1081 ∧ q ≤ 1081 ∧
      1081 + Nat.primeCounting q = p + q :=
  ⟨1061, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_1082 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1082 ∧ q ≤ 1082 ∧
      1082 + Nat.primeCounting q = p + q :=
  ⟨1063, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_1083 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1083 ∧ q ≤ 1083 ∧
      1083 + Nat.primeCounting q = p + q :=
  ⟨1069, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1084 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1084 ∧ q ≤ 1084 ∧
      1084 + Nat.primeCounting q = p + q :=
  ⟨1033, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_1085 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1085 ∧ q ≤ 1085 ∧
      1085 + Nat.primeCounting q = p + q :=
  ⟨1033, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 73 = 21 by decide +kernel]⟩
private theorem exists_1086 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1086 ∧ q ≤ 1086 ∧
      1086 + Nat.primeCounting q = p + q :=
  ⟨1061, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_1087 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1087 ∧ q ≤ 1087 ∧
      1087 + Nat.primeCounting q = p + q :=
  ⟨1039, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 67 = 19 by decide +kernel]⟩
private theorem exists_1088 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1088 ∧ q ≤ 1088 ∧
      1088 + Nat.primeCounting q = p + q :=
  ⟨1087, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1089 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1089 ∧ q ≤ 1089 ∧
      1089 + Nat.primeCounting q = p + q :=
  ⟨1087, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1090 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1090 ∧ q ≤ 1090 ∧
      1090 + Nat.primeCounting q = p + q :=
  ⟨1087, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1091 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1091 ∧ q ≤ 1091 ∧
      1091 + Nat.primeCounting q = p + q :=
  ⟨1063, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_1092 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1092 ∧ q ≤ 1092 ∧
      1092 + Nat.primeCounting q = p + q :=
  ⟨1091, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1093 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1093 ∧ q ≤ 1093 ∧
      1093 + Nat.primeCounting q = p + q :=
  ⟨1091, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1094 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1094 ∧ q ≤ 1094 ∧
      1094 + Nat.primeCounting q = p + q :=
  ⟨1093, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1095 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1095 ∧ q ≤ 1095 ∧
      1095 + Nat.primeCounting q = p + q :=
  ⟨1093, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1096 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1096 ∧ q ≤ 1096 ∧
      1096 + Nat.primeCounting q = p + q :=
  ⟨1093, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1097 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1097 ∧ q ≤ 1097 ∧
      1097 + Nat.primeCounting q = p + q :=
  ⟨1091, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1098 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1098 ∧ q ≤ 1098 ∧
      1098 + Nat.primeCounting q = p + q :=
  ⟨1097, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1099 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1099 ∧ q ≤ 1099 ∧
      1099 + Nat.primeCounting q = p + q :=
  ⟨1097, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1100 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1100 ∧ q ≤ 1100 ∧
      1100 + Nat.primeCounting q = p + q :=
  ⟨1097, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1101 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1101 ∧ q ≤ 1101 ∧
      1101 + Nat.primeCounting q = p + q :=
  ⟨1091, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1102 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1102 ∧ q ≤ 1102 ∧
      1102 + Nat.primeCounting q = p + q :=
  ⟨1091, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1103 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1103 ∧ q ≤ 1103 ∧
      1103 + Nat.primeCounting q = p + q :=
  ⟨1097, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1104 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1104 ∧ q ≤ 1104 ∧
      1104 + Nat.primeCounting q = p + q :=
  ⟨1103, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1105 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1105 ∧ q ≤ 1105 ∧
      1105 + Nat.primeCounting q = p + q :=
  ⟨1103, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1106 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1106 ∧ q ≤ 1106 ∧
      1106 + Nat.primeCounting q = p + q :=
  ⟨1103, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1107 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1107 ∧ q ≤ 1107 ∧
      1107 + Nat.primeCounting q = p + q :=
  ⟨1097, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1108 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1108 ∧ q ≤ 1108 ∧
      1108 + Nat.primeCounting q = p + q :=
  ⟨1097, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1109 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1109 ∧ q ≤ 1109 ∧
      1109 + Nat.primeCounting q = p + q :=
  ⟨1103, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1110 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1110 ∧ q ≤ 1110 ∧
      1110 + Nat.primeCounting q = p + q :=
  ⟨1109, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1111 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1111 ∧ q ≤ 1111 ∧
      1111 + Nat.primeCounting q = p + q :=
  ⟨1109, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1112 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1112 ∧ q ≤ 1112 ∧
      1112 + Nat.primeCounting q = p + q :=
  ⟨1109, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1113 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1113 ∧ q ≤ 1113 ∧
      1113 + Nat.primeCounting q = p + q :=
  ⟨1103, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1114 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1114 ∧ q ≤ 1114 ∧
      1114 + Nat.primeCounting q = p + q :=
  ⟨1103, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1115 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1115 ∧ q ≤ 1115 ∧
      1115 + Nat.primeCounting q = p + q :=
  ⟨1109, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1116 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1116 ∧ q ≤ 1116 ∧
      1116 + Nat.primeCounting q = p + q :=
  ⟨1109, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1117 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1117 ∧ q ≤ 1117 ∧
      1117 + Nat.primeCounting q = p + q :=
  ⟨1103, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1118 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1118 ∧ q ≤ 1118 ∧
      1118 + Nat.primeCounting q = p + q :=
  ⟨1117, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1119 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1119 ∧ q ≤ 1119 ∧
      1119 + Nat.primeCounting q = p + q :=
  ⟨1117, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1120 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1120 ∧ q ≤ 1120 ∧
      1120 + Nat.primeCounting q = p + q :=
  ⟨1117, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1121 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1121 ∧ q ≤ 1121 ∧
      1121 + Nat.primeCounting q = p + q :=
  ⟨1093, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_1122 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1122 ∧ q ≤ 1122 ∧
      1122 + Nat.primeCounting q = p + q :=
  ⟨1103, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_1123 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1123 ∧ q ≤ 1123 ∧
      1123 + Nat.primeCounting q = p + q :=
  ⟨1117, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1124 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1124 ∧ q ≤ 1124 ∧
      1124 + Nat.primeCounting q = p + q :=
  ⟨1123, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1125 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1125 ∧ q ≤ 1125 ∧
      1125 + Nat.primeCounting q = p + q :=
  ⟨1123, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1126 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1126 ∧ q ≤ 1126 ∧
      1126 + Nat.primeCounting q = p + q :=
  ⟨1123, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1127 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1127 ∧ q ≤ 1127 ∧
      1127 + Nat.primeCounting q = p + q :=
  ⟨1117, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1128 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1128 ∧ q ≤ 1128 ∧
      1128 + Nat.primeCounting q = p + q :=
  ⟨1117, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1129 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1129 ∧ q ≤ 1129 ∧
      1129 + Nat.primeCounting q = p + q :=
  ⟨1123, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1130 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1130 ∧ q ≤ 1130 ∧
      1130 + Nat.primeCounting q = p + q :=
  ⟨1129, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1131 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1131 ∧ q ≤ 1131 ∧
      1131 + Nat.primeCounting q = p + q :=
  ⟨1129, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1132 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1132 ∧ q ≤ 1132 ∧
      1132 + Nat.primeCounting q = p + q :=
  ⟨1129, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1133 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1133 ∧ q ≤ 1133 ∧
      1133 + Nat.primeCounting q = p + q :=
  ⟨1123, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1134 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1134 ∧ q ≤ 1134 ∧
      1134 + Nat.primeCounting q = p + q :=
  ⟨1123, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1135 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1135 ∧ q ≤ 1135 ∧
      1135 + Nat.primeCounting q = p + q :=
  ⟨1129, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1136 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1136 ∧ q ≤ 1136 ∧
      1136 + Nat.primeCounting q = p + q :=
  ⟨1129, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1137 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1137 ∧ q ≤ 1137 ∧
      1137 + Nat.primeCounting q = p + q :=
  ⟨1123, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1138 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1138 ∧ q ≤ 1138 ∧
      1138 + Nat.primeCounting q = p + q :=
  ⟨1109, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_1139 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1139 ∧ q ≤ 1139 ∧
      1139 + Nat.primeCounting q = p + q :=
  ⟨1129, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1140 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1140 ∧ q ≤ 1140 ∧
      1140 + Nat.primeCounting q = p + q :=
  ⟨1129, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1141 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1141 ∧ q ≤ 1141 ∧
      1141 + Nat.primeCounting q = p + q :=
  ⟨1109, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 47 = 15 by decide +kernel]⟩
private theorem exists_1142 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1142 ∧ q ≤ 1142 ∧
      1142 + Nat.primeCounting q = p + q :=
  ⟨1123, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_1143 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1143 ∧ q ≤ 1143 ∧
      1143 + Nat.primeCounting q = p + q :=
  ⟨1129, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1144 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1144 ∧ q ≤ 1144 ∧
      1144 + Nat.primeCounting q = p + q :=
  ⟨1093, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_1145 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1145 ∧ q ≤ 1145 ∧
      1145 + Nat.primeCounting q = p + q :=
  ⟨1117, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_1146 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1146 ∧ q ≤ 1146 ∧
      1146 + Nat.primeCounting q = p + q :=
  ⟨1117, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_1147 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1147 ∧ q ≤ 1147 ∧
      1147 + Nat.primeCounting q = p + q :=
  ⟨1087, 83, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 83 = 23 by decide +kernel]⟩
private theorem exists_1148 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1148 ∧ q ≤ 1148 ∧
      1148 + Nat.primeCounting q = p + q :=
  ⟨1129, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 29 = 10 by decide +kernel]⟩
private theorem exists_1149 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1149 ∧ q ≤ 1149 ∧
      1149 + Nat.primeCounting q = p + q :=
  ⟨1129, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_1150 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1150 ∧ q ≤ 1150 ∧
      1150 + Nat.primeCounting q = p + q :=
  ⟨1093, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_1151 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1151 ∧ q ≤ 1151 ∧
      1151 + Nat.primeCounting q = p + q :=
  ⟨1123, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_1152 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1152 ∧ q ≤ 1152 ∧
      1152 + Nat.primeCounting q = p + q :=
  ⟨1151, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1153 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1153 ∧ q ≤ 1153 ∧
      1153 + Nat.primeCounting q = p + q :=
  ⟨1151, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1154 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1154 ∧ q ≤ 1154 ∧
      1154 + Nat.primeCounting q = p + q :=
  ⟨1153, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1155 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1155 ∧ q ≤ 1155 ∧
      1155 + Nat.primeCounting q = p + q :=
  ⟨1153, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1156 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1156 ∧ q ≤ 1156 ∧
      1156 + Nat.primeCounting q = p + q :=
  ⟨1153, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1157 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1157 ∧ q ≤ 1157 ∧
      1157 + Nat.primeCounting q = p + q :=
  ⟨1151, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1158 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1158 ∧ q ≤ 1158 ∧
      1158 + Nat.primeCounting q = p + q :=
  ⟨1151, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1159 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1159 ∧ q ≤ 1159 ∧
      1159 + Nat.primeCounting q = p + q :=
  ⟨1153, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1160 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1160 ∧ q ≤ 1160 ∧
      1160 + Nat.primeCounting q = p + q :=
  ⟨1153, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1161 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1161 ∧ q ≤ 1161 ∧
      1161 + Nat.primeCounting q = p + q :=
  ⟨1151, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1162 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1162 ∧ q ≤ 1162 ∧
      1162 + Nat.primeCounting q = p + q :=
  ⟨1151, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1163 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1163 ∧ q ≤ 1163 ∧
      1163 + Nat.primeCounting q = p + q :=
  ⟨1153, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1164 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1164 ∧ q ≤ 1164 ∧
      1164 + Nat.primeCounting q = p + q :=
  ⟨1163, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1165 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1165 ∧ q ≤ 1165 ∧
      1165 + Nat.primeCounting q = p + q :=
  ⟨1163, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1166 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1166 ∧ q ≤ 1166 ∧
      1166 + Nat.primeCounting q = p + q :=
  ⟨1163, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1167 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1167 ∧ q ≤ 1167 ∧
      1167 + Nat.primeCounting q = p + q :=
  ⟨1153, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1168 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1168 ∧ q ≤ 1168 ∧
      1168 + Nat.primeCounting q = p + q :=
  ⟨1117, 71, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 71 = 20 by decide +kernel]⟩
private theorem exists_1169 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1169 ∧ q ≤ 1169 ∧
      1169 + Nat.primeCounting q = p + q :=
  ⟨1163, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1170 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1170 ∧ q ≤ 1170 ∧
      1170 + Nat.primeCounting q = p + q :=
  ⟨1163, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1171 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1171 ∧ q ≤ 1171 ∧
      1171 + Nat.primeCounting q = p + q :=
  ⟨1151, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 31 = 11 by decide +kernel]⟩
private theorem exists_1172 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1172 ∧ q ≤ 1172 ∧
      1172 + Nat.primeCounting q = p + q :=
  ⟨1171, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1173 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1173 ∧ q ≤ 1173 ∧
      1173 + Nat.primeCounting q = p + q :=
  ⟨1171, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1174 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1174 ∧ q ≤ 1174 ∧
      1174 + Nat.primeCounting q = p + q :=
  ⟨1171, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1175 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1175 ∧ q ≤ 1175 ∧
      1175 + Nat.primeCounting q = p + q :=
  ⟨1123, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 73 = 21 by decide +kernel]⟩
private theorem exists_1176 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1176 ∧ q ≤ 1176 ∧
      1176 + Nat.primeCounting q = p + q :=
  ⟨1151, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 37 = 12 by decide +kernel]⟩
private theorem exists_1177 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1177 ∧ q ≤ 1177 ∧
      1177 + Nat.primeCounting q = p + q :=
  ⟨1171, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1178 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1178 ∧ q ≤ 1178 ∧
      1178 + Nat.primeCounting q = p + q :=
  ⟨1171, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩
private theorem exists_1179 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1179 ∧ q ≤ 1179 ∧
      1179 + Nat.primeCounting q = p + q :=
  ⟨1151, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 41 = 13 by decide +kernel]⟩
private theorem exists_1180 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1180 ∧ q ≤ 1180 ∧
      1180 + Nat.primeCounting q = p + q :=
  ⟨1151, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 43 = 14 by decide +kernel]⟩
private theorem exists_1181 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1181 ∧ q ≤ 1181 ∧
      1181 + Nat.primeCounting q = p + q :=
  ⟨1171, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1182 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1182 ∧ q ≤ 1182 ∧
      1182 + Nat.primeCounting q = p + q :=
  ⟨1181, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1183 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1183 ∧ q ≤ 1183 ∧
      1183 + Nat.primeCounting q = p + q :=
  ⟨1181, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1184 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1184 ∧ q ≤ 1184 ∧
      1184 + Nat.primeCounting q = p + q :=
  ⟨1181, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1185 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1185 ∧ q ≤ 1185 ∧
      1185 + Nat.primeCounting q = p + q :=
  ⟨1171, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 23 = 9 by decide +kernel]⟩
private theorem exists_1186 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1186 ∧ q ≤ 1186 ∧
      1186 + Nat.primeCounting q = p + q :=
  ⟨1129, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 79 = 22 by decide +kernel]⟩
private theorem exists_1187 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1187 ∧ q ≤ 1187 ∧
      1187 + Nat.primeCounting q = p + q :=
  ⟨1181, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1188 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1188 ∧ q ≤ 1188 ∧
      1188 + Nat.primeCounting q = p + q :=
  ⟨1187, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1189 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1189 ∧ q ≤ 1189 ∧
      1189 + Nat.primeCounting q = p + q :=
  ⟨1187, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1190 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1190 ∧ q ≤ 1190 ∧
      1190 + Nat.primeCounting q = p + q :=
  ⟨1187, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1191 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1191 ∧ q ≤ 1191 ∧
      1191 + Nat.primeCounting q = p + q :=
  ⟨1181, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1192 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1192 ∧ q ≤ 1192 ∧
      1192 + Nat.primeCounting q = p + q :=
  ⟨1181, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1193 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1193 ∧ q ≤ 1193 ∧
      1193 + Nat.primeCounting q = p + q :=
  ⟨1187, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1194 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1194 ∧ q ≤ 1194 ∧
      1194 + Nat.primeCounting q = p + q :=
  ⟨1193, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 3 = 2 by decide +kernel]⟩
private theorem exists_1195 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1195 ∧ q ≤ 1195 ∧
      1195 + Nat.primeCounting q = p + q :=
  ⟨1193, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 5 = 3 by decide +kernel]⟩
private theorem exists_1196 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1196 ∧ q ≤ 1196 ∧
      1196 + Nat.primeCounting q = p + q :=
  ⟨1193, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 7 = 4 by decide +kernel]⟩
private theorem exists_1197 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1197 ∧ q ≤ 1197 ∧
      1197 + Nat.primeCounting q = p + q :=
  ⟨1187, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 17 = 7 by decide +kernel]⟩
private theorem exists_1198 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1198 ∧ q ≤ 1198 ∧
      1198 + Nat.primeCounting q = p + q :=
  ⟨1187, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 19 = 8 by decide +kernel]⟩
private theorem exists_1199 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1199 ∧ q ≤ 1199 ∧
      1199 + Nat.primeCounting q = p + q :=
  ⟨1193, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 11 = 5 by decide +kernel]⟩
private theorem exists_1200 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ 1200 ∧ q ≤ 1200 ∧
      1200 + Nat.primeCounting q = p + q :=
  ⟨1193, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [show Nat.primeCounting 13 = 6 by decide +kernel]⟩

private theorem block_1051_1075 (n : ℕ) (hlo : 1051 ≤ n) (hhi : n ≤ 1075) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_1076_1100 (n : ℕ) (hlo : 1076 ≤ n) (hhi : n ≤ 1100) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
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

private theorem of_range (n : ℕ) (hlo : 1051 ≤ n) (hN : n ≤ 1200) (h0 : 3 < n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q := by
  rcases Nat.lt_or_ge n 1076 with h1076 | h1076
  · exact block_1051_1075 n hlo (Nat.lt_succ_iff.mp h1076) h0
  rcases Nat.lt_or_ge n 1101 with h1101 | h1101
  · exact block_1076_1100 n h1076 (Nat.lt_succ_iff.mp h1101) h0
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n h1101 (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  exact block_1176_1200 n h1176 hN h0

def H1 : Prop := ∀ n : ℕ, 1050 < n → n ≤ 1200 → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

def H2 : Prop := ∀ n : ℕ, 1200 < n → 3 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ 2 ∧ q ≠ 2 ∧ p ≤ n ∧ q ≤ n ∧
      n + Nat.primeCounting q = p + q

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1051 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1200
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a232463_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

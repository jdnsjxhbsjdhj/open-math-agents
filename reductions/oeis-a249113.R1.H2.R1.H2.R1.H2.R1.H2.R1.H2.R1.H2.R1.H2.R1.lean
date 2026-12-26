import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1220 (cases in [1071, 1220]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1071 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1071 + k₁ * (k₁ + 1) / 2).Prime ∧ (1071 + k₂ * (k₂ + 1) / 2).Prime ∧ (1071 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 43, 79, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1072 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1072 + k₁ * (k₁ + 1) / 2).Prime ∧ (1072 + k₂ * (k₂ + 1) / 2).Prime ∧ (1072 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1073 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1073 + k₁ * (k₁ + 1) / 2).Prime ∧ (1073 + k₂ * (k₂ + 1) / 2).Prime ∧ (1073 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1074 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1074 + k₁ * (k₁ + 1) / 2).Prime ∧ (1074 + k₂ * (k₂ + 1) / 2).Prime ∧ (1074 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1075 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1075 + k₁ * (k₁ + 1) / 2).Prime ∧ (1075 + k₂ * (k₂ + 1) / 2).Prime ∧ (1075 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 12, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1076 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1076 + k₁ * (k₁ + 1) / 2).Prime ∧ (1076 + k₂ * (k₂ + 1) / 2).Prime ∧ (1076 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1077 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1077 + k₁ * (k₁ + 1) / 2).Prime ∧ (1077 + k₂ * (k₂ + 1) / 2).Prime ∧ (1077 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1078 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1078 + k₁ * (k₁ + 1) / 2).Prime ∧ (1078 + k₂ * (k₂ + 1) / 2).Prime ∧ (1078 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1079 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1079 + k₁ * (k₁ + 1) / 2).Prime ∧ (1079 + k₂ * (k₂ + 1) / 2).Prime ∧ (1079 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨20, 32, 35, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1080 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1080 + k₁ * (k₁ + 1) / 2).Prime ∧ (1080 + k₂ * (k₂ + 1) / 2).Prime ∧ (1080 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1081 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1081 + k₁ * (k₁ + 1) / 2).Prime ∧ (1081 + k₂ * (k₂ + 1) / 2).Prime ∧ (1081 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1082 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1082 + k₁ * (k₁ + 1) / 2).Prime ∧ (1082 + k₂ * (k₂ + 1) / 2).Prime ∧ (1082 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1083 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1083 + k₁ * (k₁ + 1) / 2).Prime ∧ (1083 + k₂ * (k₂ + 1) / 2).Prime ∧ (1083 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1084 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1084 + k₁ * (k₁ + 1) / 2).Prime ∧ (1084 + k₂ * (k₂ + 1) / 2).Prime ∧ (1084 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1085 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1085 + k₁ * (k₁ + 1) / 2).Prime ∧ (1085 + k₂ * (k₂ + 1) / 2).Prime ∧ (1085 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1086 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1086 + k₁ * (k₁ + 1) / 2).Prime ∧ (1086 + k₂ * (k₂ + 1) / 2).Prime ∧ (1086 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 37, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1087 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1087 + k₁ * (k₁ + 1) / 2).Prime ∧ (1087 + k₂ * (k₂ + 1) / 2).Prime ∧ (1087 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1088 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1088 + k₁ * (k₁ + 1) / 2).Prime ∧ (1088 + k₂ * (k₂ + 1) / 2).Prime ∧ (1088 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1089 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1089 + k₁ * (k₁ + 1) / 2).Prime ∧ (1089 + k₂ * (k₂ + 1) / 2).Prime ∧ (1089 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1090 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1090 + k₁ * (k₁ + 1) / 2).Prime ∧ (1090 + k₂ * (k₂ + 1) / 2).Prime ∧ (1090 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1091 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1091 + k₁ * (k₁ + 1) / 2).Prime ∧ (1091 + k₂ * (k₂ + 1) / 2).Prime ∧ (1091 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1092 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1092 + k₁ * (k₁ + 1) / 2).Prime ∧ (1092 + k₂ * (k₂ + 1) / 2).Prime ∧ (1092 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 58, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1093 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1093 + k₁ * (k₁ + 1) / 2).Prime ∧ (1093 + k₂ * (k₂ + 1) / 2).Prime ∧ (1093 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1094 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1094 + k₁ * (k₁ + 1) / 2).Prime ∧ (1094 + k₂ * (k₂ + 1) / 2).Prime ∧ (1094 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1095 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1095 + k₁ * (k₁ + 1) / 2).Prime ∧ (1095 + k₂ * (k₂ + 1) / 2).Prime ∧ (1095 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1096 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1096 + k₁ * (k₁ + 1) / 2).Prime ∧ (1096 + k₂ * (k₂ + 1) / 2).Prime ∧ (1096 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1097 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1097 + k₁ * (k₁ + 1) / 2).Prime ∧ (1097 + k₂ * (k₂ + 1) / 2).Prime ∧ (1097 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1098 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1098 + k₁ * (k₁ + 1) / 2).Prime ∧ (1098 + k₂ * (k₂ + 1) / 2).Prime ∧ (1098 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1099 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1099 + k₁ * (k₁ + 1) / 2).Prime ∧ (1099 + k₂ * (k₂ + 1) / 2).Prime ∧ (1099 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1100 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1100 + k₁ * (k₁ + 1) / 2).Prime ∧ (1100 + k₂ * (k₂ + 1) / 2).Prime ∧ (1100 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 26, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1101 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1101 + k₁ * (k₁ + 1) / 2).Prime ∧ (1101 + k₂ * (k₂ + 1) / 2).Prime ∧ (1101 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1102 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1102 + k₁ * (k₁ + 1) / 2).Prime ∧ (1102 + k₂ * (k₂ + 1) / 2).Prime ∧ (1102 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1103 + k₁ * (k₁ + 1) / 2).Prime ∧ (1103 + k₂ * (k₂ + 1) / 2).Prime ∧ (1103 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1104 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1104 + k₁ * (k₁ + 1) / 2).Prime ∧ (1104 + k₂ * (k₂ + 1) / 2).Prime ∧ (1104 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 34, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1105 + k₁ * (k₁ + 1) / 2).Prime ∧ (1105 + k₂ * (k₂ + 1) / 2).Prime ∧ (1105 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 23, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1106 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1106 + k₁ * (k₁ + 1) / 2).Prime ∧ (1106 + k₂ * (k₂ + 1) / 2).Prime ∧ (1106 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1107 + k₁ * (k₁ + 1) / 2).Prime ∧ (1107 + k₂ * (k₂ + 1) / 2).Prime ∧ (1107 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1108 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1108 + k₁ * (k₁ + 1) / 2).Prime ∧ (1108 + k₂ * (k₂ + 1) / 2).Prime ∧ (1108 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1109 + k₁ * (k₁ + 1) / 2).Prime ∧ (1109 + k₂ * (k₂ + 1) / 2).Prime ∧ (1109 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1110 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1110 + k₁ * (k₁ + 1) / 2).Prime ∧ (1110 + k₂ * (k₂ + 1) / 2).Prime ∧ (1110 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 61, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1111 + k₁ * (k₁ + 1) / 2).Prime ∧ (1111 + k₂ * (k₂ + 1) / 2).Prime ∧ (1111 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1112 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1112 + k₁ * (k₁ + 1) / 2).Prime ∧ (1112 + k₂ * (k₂ + 1) / 2).Prime ∧ (1112 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 18, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1113 + k₁ * (k₁ + 1) / 2).Prime ∧ (1113 + k₂ * (k₂ + 1) / 2).Prime ∧ (1113 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1114 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1114 + k₁ * (k₁ + 1) / 2).Prime ∧ (1114 + k₂ * (k₂ + 1) / 2).Prime ∧ (1114 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1115 + k₁ * (k₁ + 1) / 2).Prime ∧ (1115 + k₂ * (k₂ + 1) / 2).Prime ∧ (1115 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1116 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1116 + k₁ * (k₁ + 1) / 2).Prime ∧ (1116 + k₂ * (k₂ + 1) / 2).Prime ∧ (1116 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1117 + k₁ * (k₁ + 1) / 2).Prime ∧ (1117 + k₂ * (k₂ + 1) / 2).Prime ∧ (1117 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1118 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1118 + k₁ * (k₁ + 1) / 2).Prime ∧ (1118 + k₂ * (k₂ + 1) / 2).Prime ∧ (1118 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1119 + k₁ * (k₁ + 1) / 2).Prime ∧ (1119 + k₂ * (k₂ + 1) / 2).Prime ∧ (1119 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 55, 115, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1120 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1120 + k₁ * (k₁ + 1) / 2).Prime ∧ (1120 + k₂ * (k₂ + 1) / 2).Prime ∧ (1120 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1121 + k₁ * (k₁ + 1) / 2).Prime ∧ (1121 + k₂ * (k₂ + 1) / 2).Prime ∧ (1121 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 27, 36, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1122 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1122 + k₁ * (k₁ + 1) / 2).Prime ∧ (1122 + k₂ * (k₂ + 1) / 2).Prime ∧ (1122 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1123 + k₁ * (k₁ + 1) / 2).Prime ∧ (1123 + k₂ * (k₂ + 1) / 2).Prime ∧ (1123 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1124 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1124 + k₁ * (k₁ + 1) / 2).Prime ∧ (1124 + k₂ * (k₂ + 1) / 2).Prime ∧ (1124 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 17, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1125 + k₁ * (k₁ + 1) / 2).Prime ∧ (1125 + k₂ * (k₂ + 1) / 2).Prime ∧ (1125 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1126 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1126 + k₁ * (k₁ + 1) / 2).Prime ∧ (1126 + k₂ * (k₂ + 1) / 2).Prime ∧ (1126 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1127 + k₁ * (k₁ + 1) / 2).Prime ∧ (1127 + k₂ * (k₂ + 1) / 2).Prime ∧ (1127 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1128 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1128 + k₁ * (k₁ + 1) / 2).Prime ∧ (1128 + k₂ * (k₂ + 1) / 2).Prime ∧ (1128 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1129 + k₁ * (k₁ + 1) / 2).Prime ∧ (1129 + k₂ * (k₂ + 1) / 2).Prime ∧ (1129 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 19, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1130 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1130 + k₁ * (k₁ + 1) / 2).Prime ∧ (1130 + k₂ * (k₂ + 1) / 2).Prime ∧ (1130 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1131 + k₁ * (k₁ + 1) / 2).Prime ∧ (1131 + k₂ * (k₂ + 1) / 2).Prime ∧ (1131 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 31, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1132 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1132 + k₁ * (k₁ + 1) / 2).Prime ∧ (1132 + k₂ * (k₂ + 1) / 2).Prime ∧ (1132 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1133 + k₁ * (k₁ + 1) / 2).Prime ∧ (1133 + k₂ * (k₂ + 1) / 2).Prime ∧ (1133 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨23, 24, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1134 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1134 + k₁ * (k₁ + 1) / 2).Prime ∧ (1134 + k₂ * (k₂ + 1) / 2).Prime ∧ (1134 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 85, 109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1135 + k₁ * (k₁ + 1) / 2).Prime ∧ (1135 + k₂ * (k₂ + 1) / 2).Prime ∧ (1135 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1136 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1136 + k₁ * (k₁ + 1) / 2).Prime ∧ (1136 + k₂ * (k₂ + 1) / 2).Prime ∧ (1136 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1137 + k₁ * (k₁ + 1) / 2).Prime ∧ (1137 + k₂ * (k₂ + 1) / 2).Prime ∧ (1137 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1138 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1138 + k₁ * (k₁ + 1) / 2).Prime ∧ (1138 + k₂ * (k₂ + 1) / 2).Prime ∧ (1138 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1139 + k₁ * (k₁ + 1) / 2).Prime ∧ (1139 + k₂ * (k₂ + 1) / 2).Prime ∧ (1139 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1140 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1140 + k₁ * (k₁ + 1) / 2).Prime ∧ (1140 + k₂ * (k₂ + 1) / 2).Prime ∧ (1140 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 46, 58, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1141 + k₁ * (k₁ + 1) / 2).Prime ∧ (1141 + k₂ * (k₂ + 1) / 2).Prime ∧ (1141 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1142 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1142 + k₁ * (k₁ + 1) / 2).Prime ∧ (1142 + k₂ * (k₂ + 1) / 2).Prime ∧ (1142 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1143 + k₁ * (k₁ + 1) / 2).Prime ∧ (1143 + k₂ * (k₂ + 1) / 2).Prime ∧ (1143 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1144 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1144 + k₁ * (k₁ + 1) / 2).Prime ∧ (1144 + k₂ * (k₂ + 1) / 2).Prime ∧ (1144 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 17, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1145 + k₁ * (k₁ + 1) / 2).Prime ∧ (1145 + k₂ * (k₂ + 1) / 2).Prime ∧ (1145 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1146 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1146 + k₁ * (k₁ + 1) / 2).Prime ∧ (1146 + k₂ * (k₂ + 1) / 2).Prime ∧ (1146 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1147 + k₁ * (k₁ + 1) / 2).Prime ∧ (1147 + k₂ * (k₂ + 1) / 2).Prime ∧ (1147 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1148 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1148 + k₁ * (k₁ + 1) / 2).Prime ∧ (1148 + k₂ * (k₂ + 1) / 2).Prime ∧ (1148 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1149 + k₁ * (k₁ + 1) / 2).Prime ∧ (1149 + k₂ * (k₂ + 1) / 2).Prime ∧ (1149 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨55, 64, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1150 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1150 + k₁ * (k₁ + 1) / 2).Prime ∧ (1150 + k₂ * (k₂ + 1) / 2).Prime ∧ (1150 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1151 + k₁ * (k₁ + 1) / 2).Prime ∧ (1151 + k₂ * (k₂ + 1) / 2).Prime ∧ (1151 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1152 + k₁ * (k₁ + 1) / 2).Prime ∧ (1152 + k₂ * (k₂ + 1) / 2).Prime ∧ (1152 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 34, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1153 + k₁ * (k₁ + 1) / 2).Prime ∧ (1153 + k₂ * (k₂ + 1) / 2).Prime ∧ (1153 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1154 + k₁ * (k₁ + 1) / 2).Prime ∧ (1154 + k₂ * (k₂ + 1) / 2).Prime ∧ (1154 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 17, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1155 + k₁ * (k₁ + 1) / 2).Prime ∧ (1155 + k₂ * (k₂ + 1) / 2).Prime ∧ (1155 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 67, 127, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1156 + k₁ * (k₁ + 1) / 2).Prime ∧ (1156 + k₂ * (k₂ + 1) / 2).Prime ∧ (1156 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1157 + k₁ * (k₁ + 1) / 2).Prime ∧ (1157 + k₂ * (k₂ + 1) / 2).Prime ∧ (1157 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1158 + k₁ * (k₁ + 1) / 2).Prime ∧ (1158 + k₂ * (k₂ + 1) / 2).Prime ∧ (1158 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1159 + k₁ * (k₁ + 1) / 2).Prime ∧ (1159 + k₂ * (k₂ + 1) / 2).Prime ∧ (1159 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1160 + k₁ * (k₁ + 1) / 2).Prime ∧ (1160 + k₂ * (k₂ + 1) / 2).Prime ∧ (1160 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 26, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1161 + k₁ * (k₁ + 1) / 2).Prime ∧ (1161 + k₂ * (k₂ + 1) / 2).Prime ∧ (1161 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1162 + k₁ * (k₁ + 1) / 2).Prime ∧ (1162 + k₂ * (k₂ + 1) / 2).Prime ∧ (1162 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1163 + k₁ * (k₁ + 1) / 2).Prime ∧ (1163 + k₂ * (k₂ + 1) / 2).Prime ∧ (1163 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1164 + k₁ * (k₁ + 1) / 2).Prime ∧ (1164 + k₂ * (k₂ + 1) / 2).Prime ∧ (1164 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 34, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1165 + k₁ * (k₁ + 1) / 2).Prime ∧ (1165 + k₂ * (k₂ + 1) / 2).Prime ∧ (1165 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1166 + k₁ * (k₁ + 1) / 2).Prime ∧ (1166 + k₂ * (k₂ + 1) / 2).Prime ∧ (1166 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1167 + k₁ * (k₁ + 1) / 2).Prime ∧ (1167 + k₂ * (k₂ + 1) / 2).Prime ∧ (1167 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1168 + k₁ * (k₁ + 1) / 2).Prime ∧ (1168 + k₂ * (k₂ + 1) / 2).Prime ∧ (1168 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1169 + k₁ * (k₁ + 1) / 2).Prime ∧ (1169 + k₂ * (k₂ + 1) / 2).Prime ∧ (1169 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 32, 39, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1170 + k₁ * (k₁ + 1) / 2).Prime ∧ (1170 + k₂ * (k₂ + 1) / 2).Prime ∧ (1170 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1171 + k₁ * (k₁ + 1) / 2).Prime ∧ (1171 + k₂ * (k₂ + 1) / 2).Prime ∧ (1171 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1172 + k₁ * (k₁ + 1) / 2).Prime ∧ (1172 + k₂ * (k₂ + 1) / 2).Prime ∧ (1172 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1173 + k₁ * (k₁ + 1) / 2).Prime ∧ (1173 + k₂ * (k₂ + 1) / 2).Prime ∧ (1173 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1174 + k₁ * (k₁ + 1) / 2).Prime ∧ (1174 + k₂ * (k₂ + 1) / 2).Prime ∧ (1174 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1175 + k₁ * (k₁ + 1) / 2).Prime ∧ (1175 + k₂ * (k₂ + 1) / 2).Prime ∧ (1175 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 23, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1176 + k₁ * (k₁ + 1) / 2).Prime ∧ (1176 + k₂ * (k₂ + 1) / 2).Prime ∧ (1176 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1177 + k₁ * (k₁ + 1) / 2).Prime ∧ (1177 + k₂ * (k₂ + 1) / 2).Prime ∧ (1177 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1178 + k₁ * (k₁ + 1) / 2).Prime ∧ (1178 + k₂ * (k₂ + 1) / 2).Prime ∧ (1178 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1179 + k₁ * (k₁ + 1) / 2).Prime ∧ (1179 + k₂ * (k₂ + 1) / 2).Prime ∧ (1179 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨40, 52, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1180 + k₁ * (k₁ + 1) / 2).Prime ∧ (1180 + k₂ * (k₂ + 1) / 2).Prime ∧ (1180 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1181 + k₁ * (k₁ + 1) / 2).Prime ∧ (1181 + k₂ * (k₂ + 1) / 2).Prime ∧ (1181 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1182 + k₁ * (k₁ + 1) / 2).Prime ∧ (1182 + k₂ * (k₂ + 1) / 2).Prime ∧ (1182 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 34, 94, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1183 + k₁ * (k₁ + 1) / 2).Prime ∧ (1183 + k₂ * (k₂ + 1) / 2).Prime ∧ (1183 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1184 + k₁ * (k₁ + 1) / 2).Prime ∧ (1184 + k₂ * (k₂ + 1) / 2).Prime ∧ (1184 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1185 + k₁ * (k₁ + 1) / 2).Prime ∧ (1185 + k₂ * (k₂ + 1) / 2).Prime ∧ (1185 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1186 + k₁ * (k₁ + 1) / 2).Prime ∧ (1186 + k₂ * (k₂ + 1) / 2).Prime ∧ (1186 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1187 + k₁ * (k₁ + 1) / 2).Prime ∧ (1187 + k₂ * (k₂ + 1) / 2).Prime ∧ (1187 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1188 + k₁ * (k₁ + 1) / 2).Prime ∧ (1188 + k₂ * (k₂ + 1) / 2).Prime ∧ (1188 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 34, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1189 + k₁ * (k₁ + 1) / 2).Prime ∧ (1189 + k₂ * (k₂ + 1) / 2).Prime ∧ (1189 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 20, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1190 + k₁ * (k₁ + 1) / 2).Prime ∧ (1190 + k₂ * (k₂ + 1) / 2).Prime ∧ (1190 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 18, 38, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1191 + k₁ * (k₁ + 1) / 2).Prime ∧ (1191 + k₂ * (k₂ + 1) / 2).Prime ∧ (1191 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1192 + k₁ * (k₁ + 1) / 2).Prime ∧ (1192 + k₂ * (k₂ + 1) / 2).Prime ∧ (1192 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1193 + k₁ * (k₁ + 1) / 2).Prime ∧ (1193 + k₂ * (k₂ + 1) / 2).Prime ∧ (1193 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1194 + k₁ * (k₁ + 1) / 2).Prime ∧ (1194 + k₂ * (k₂ + 1) / 2).Prime ∧ (1194 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1195 + k₁ * (k₁ + 1) / 2).Prime ∧ (1195 + k₂ * (k₂ + 1) / 2).Prime ∧ (1195 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1196 + k₁ * (k₁ + 1) / 2).Prime ∧ (1196 + k₂ * (k₂ + 1) / 2).Prime ∧ (1196 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1197 + k₁ * (k₁ + 1) / 2).Prime ∧ (1197 + k₂ * (k₂ + 1) / 2).Prime ∧ (1197 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1198 + k₁ * (k₁ + 1) / 2).Prime ∧ (1198 + k₂ * (k₂ + 1) / 2).Prime ∧ (1198 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1199 + k₁ * (k₁ + 1) / 2).Prime ∧ (1199 + k₂ * (k₂ + 1) / 2).Prime ∧ (1199 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1200 + k₁ * (k₁ + 1) / 2).Prime ∧ (1200 + k₂ * (k₂ + 1) / 2).Prime ∧ (1200 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1201 + k₁ * (k₁ + 1) / 2).Prime ∧ (1201 + k₂ * (k₂ + 1) / 2).Prime ∧ (1201 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1202 + k₁ * (k₁ + 1) / 2).Prime ∧ (1202 + k₂ * (k₂ + 1) / 2).Prime ∧ (1202 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1203 + k₁ * (k₁ + 1) / 2).Prime ∧ (1203 + k₂ * (k₂ + 1) / 2).Prime ∧ (1203 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1204 + k₁ * (k₁ + 1) / 2).Prime ∧ (1204 + k₂ * (k₂ + 1) / 2).Prime ∧ (1204 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1205 + k₁ * (k₁ + 1) / 2).Prime ∧ (1205 + k₂ * (k₂ + 1) / 2).Prime ∧ (1205 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 23, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1206 + k₁ * (k₁ + 1) / 2).Prime ∧ (1206 + k₂ * (k₂ + 1) / 2).Prime ∧ (1206 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1207 + k₁ * (k₁ + 1) / 2).Prime ∧ (1207 + k₂ * (k₂ + 1) / 2).Prime ∧ (1207 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1208 + k₁ * (k₁ + 1) / 2).Prime ∧ (1208 + k₂ * (k₂ + 1) / 2).Prime ∧ (1208 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1209 + k₁ * (k₁ + 1) / 2).Prime ∧ (1209 + k₂ * (k₂ + 1) / 2).Prime ∧ (1209 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1210 + k₁ * (k₁ + 1) / 2).Prime ∧ (1210 + k₂ * (k₂ + 1) / 2).Prime ∧ (1210 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1211 + k₁ * (k₁ + 1) / 2).Prime ∧ (1211 + k₂ * (k₂ + 1) / 2).Prime ∧ (1211 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1212 + k₁ * (k₁ + 1) / 2).Prime ∧ (1212 + k₂ * (k₂ + 1) / 2).Prime ∧ (1212 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1213 + k₁ * (k₁ + 1) / 2).Prime ∧ (1213 + k₂ * (k₂ + 1) / 2).Prime ∧ (1213 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1214 + k₁ * (k₁ + 1) / 2).Prime ∧ (1214 + k₂ * (k₂ + 1) / 2).Prime ∧ (1214 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1215 + k₁ * (k₁ + 1) / 2).Prime ∧ (1215 + k₂ * (k₂ + 1) / 2).Prime ∧ (1215 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨28, 43, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1216 + k₁ * (k₁ + 1) / 2).Prime ∧ (1216 + k₂ * (k₂ + 1) / 2).Prime ∧ (1216 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1217 + k₁ * (k₁ + 1) / 2).Prime ∧ (1217 + k₂ * (k₂ + 1) / 2).Prime ∧ (1217 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1218 + k₁ * (k₁ + 1) / 2).Prime ∧ (1218 + k₂ * (k₂ + 1) / 2).Prime ∧ (1218 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 25, 61, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1219 + k₁ * (k₁ + 1) / 2).Prime ∧ (1219 + k₂ * (k₂ + 1) / 2).Prime ∧ (1219 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1220 + k₁ * (k₁ + 1) / 2).Prime ∧ (1220 + k₂ * (k₂ + 1) / 2).Prime ∧ (1220 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1071
  · exact exists_1072
  · exact exists_1073
  · exact exists_1074
  · exact exists_1075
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
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1096
  · exact exists_1097
  · exact exists_1098
  · exact exists_1099
  · exact exists_1100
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
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1121
  · exact exists_1122
  · exact exists_1123
  · exact exists_1124
  · exact exists_1125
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
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1146
  · exact exists_1147
  · exact exists_1148
  · exact exists_1149
  · exact exists_1150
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
private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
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
private theorem block_1196_1220 (n : ℕ) (hlo : 1196 ≤ n) (hhi : n ≤ 1220) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  interval_cases n
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220

private theorem of_range (n : ℕ) (hlo : 1071 ≤ n) (hN : n ≤ 1220) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
  rcases Nat.lt_or_ge n 1096 with h1096 | h1096
  · exact block_1071_1095 n hlo (Nat.lt_succ_iff.mp h1096) h0
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact block_1096_1120 n h1096 (Nat.lt_succ_iff.mp h1121) h0
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact block_1121_1145 n h1121 (Nat.lt_succ_iff.mp h1146) h0
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact block_1146_1170 n h1146 (Nat.lt_succ_iff.mp h1171) h0
  rcases Nat.lt_or_ge n 1196 with h1196 | h1196
  · exact block_1171_1195 n h1171 (Nat.lt_succ_iff.mp h1196) h0
  exact block_1196_1220 n h1196 hN h0

def H1 : Prop := ∀ n : ℕ, 1070 < n → n ≤ 1220 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1220 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1071 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1220
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

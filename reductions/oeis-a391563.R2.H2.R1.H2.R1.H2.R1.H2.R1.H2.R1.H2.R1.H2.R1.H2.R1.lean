import OMAReductions.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1220 (cases in [1071, 1220]). -/

namespace OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1071 (hc1 : Odd 1071) (hc2 : ¬ (1071 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1071 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1072 (hc1 : Odd 1072) (hc2 : ¬ (1072 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1072 :=
  by exact absurd hc1 (by decide)
private theorem exists_1073 (hc1 : Odd 1073) (hc2 : ¬ (1073 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1073 :=
  by exact ⟨1039, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1074 (hc1 : Odd 1074) (hc2 : ¬ (1074 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1074 :=
  by exact absurd hc1 (by decide)
private theorem exists_1075 (hc1 : Odd 1075) (hc2 : ¬ (1075 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1075 :=
  by exact ⟨983, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1076 (hc1 : Odd 1076) (hc2 : ¬ (1076 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1076 :=
  by exact absurd hc1 (by decide)
private theorem exists_1077 (hc1 : Odd 1077) (hc2 : ¬ (1077 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1077 :=
  by exact ⟨1063, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1078 (hc1 : Odd 1078) (hc2 : ¬ (1078 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1078 :=
  by exact absurd hc1 (by decide)
private theorem exists_1079 (hc1 : Odd 1079) (hc2 : ¬ (1079 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1079 :=
  by exact ⟨1063, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1080 (hc1 : Odd 1080) (hc2 : ¬ (1080 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1080 :=
  by exact absurd hc1 (by decide)
private theorem exists_1081 (hc1 : Odd 1081) (hc2 : ¬ (1081 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1081 :=
  by exact ⟨1049, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1082 (hc1 : Odd 1082) (hc2 : ¬ (1082 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1082 :=
  by exact absurd hc1 (by decide)
private theorem exists_1083 (hc1 : Odd 1083) (hc2 : ¬ (1083 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1083 :=
  by exact ⟨1051, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1084 (hc1 : Odd 1084) (hc2 : ¬ (1084 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1084 :=
  by exact absurd hc1 (by decide)
private theorem exists_1085 (hc1 : Odd 1085) (hc2 : ¬ (1085 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1085 :=
  by exact ⟨1051, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1086 (hc1 : Odd 1086) (hc2 : ¬ (1086 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1086 :=
  by exact absurd hc1 (by decide)
private theorem exists_1087 (hc1 : Odd 1087) (hc2 : ¬ (1087 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1087 :=
  by exact ⟨1013, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1088 (hc1 : Odd 1088) (hc2 : ¬ (1088 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1088 :=
  by exact absurd hc1 (by decide)
private theorem exists_1089 (hc1 : Odd 1089) (hc2 : ¬ (1089 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1089 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1090 (hc1 : Odd 1090) (hc2 : ¬ (1090 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1090 :=
  by exact absurd hc1 (by decide)
private theorem exists_1091 (hc1 : Odd 1091) (hc2 : ¬ (1091 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1091 :=
  by exact ⟨769, 223, by norm_num, by norm_num, by decide⟩
private theorem exists_1092 (hc1 : Odd 1092) (hc2 : ¬ (1092 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1092 :=
  by exact absurd hc1 (by decide)
private theorem exists_1093 (hc1 : Odd 1093) (hc2 : ¬ (1093 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1093 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1094 (hc1 : Odd 1094) (hc2 : ¬ (1094 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1094 :=
  by exact absurd hc1 (by decide)
private theorem exists_1095 (hc1 : Odd 1095) (hc2 : ¬ (1095 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1095 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1096 (hc1 : Odd 1096) (hc2 : ¬ (1096 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1096 :=
  by exact absurd hc1 (by decide)
private theorem exists_1097 (hc1 : Odd 1097) (hc2 : ¬ (1097 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1097 :=
  by exact ⟨1063, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1098 (hc1 : Odd 1098) (hc2 : ¬ (1098 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1098 :=
  by exact absurd hc1 (by decide)
private theorem exists_1099 (hc1 : Odd 1099) (hc2 : ¬ (1099 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1099 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1100 (hc1 : Odd 1100) (hc2 : ¬ (1100 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1100 :=
  by exact absurd hc1 (by decide)
private theorem exists_1101 (hc1 : Odd 1101) (hc2 : ¬ (1101 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1101 :=
  by exact ⟨1069, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1102 (hc1 : Odd 1102) (hc2 : ¬ (1102 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1102 :=
  by exact absurd hc1 (by decide)
private theorem exists_1103 (hc1 : Odd 1103) (hc2 : ¬ (1103 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1103 :=
  by exact ⟨1069, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1104 (hc1 : Odd 1104) (hc2 : ¬ (1104 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1104 :=
  by exact absurd hc1 (by decide)
private theorem exists_1105 (hc1 : Odd 1105) (hc2 : ¬ (1105 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1105 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1106 (hc1 : Odd 1106) (hc2 : ¬ (1106 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1106 :=
  by exact absurd hc1 (by decide)
private theorem exists_1107 (hc1 : Odd 1107) (hc2 : ¬ (1107 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1107 :=
  by exact ⟨1093, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1108 (hc1 : Odd 1108) (hc2 : ¬ (1108 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1108 :=
  by exact absurd hc1 (by decide)
private theorem exists_1109 (hc1 : Odd 1109) (hc2 : ¬ (1109 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1109 :=
  by exact ⟨1093, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1110 (hc1 : Odd 1110) (hc2 : ¬ (1110 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1110 :=
  by exact absurd hc1 (by decide)
private theorem exists_1111 (hc1 : Odd 1111) (hc2 : ¬ (1111 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1111 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1112 (hc1 : Odd 1112) (hc2 : ¬ (1112 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1112 :=
  by exact absurd hc1 (by decide)
private theorem exists_1113 (hc1 : Odd 1113) (hc2 : ¬ (1113 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1113 :=
  by exact ⟨1021, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1114 (hc1 : Odd 1114) (hc2 : ¬ (1114 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1114 :=
  by exact absurd hc1 (by decide)
private theorem exists_1115 (hc1 : Odd 1115) (hc2 : ¬ (1115 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1115 :=
  by exact ⟨1039, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1116 (hc1 : Odd 1116) (hc2 : ¬ (1116 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1116 :=
  by exact absurd hc1 (by decide)
private theorem exists_1117 (hc1 : Odd 1117) (hc2 : ¬ (1117 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1117 :=
  by exact ⟨1103, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1118 (hc1 : Odd 1118) (hc2 : ¬ (1118 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1118 :=
  by exact absurd hc1 (by decide)
private theorem exists_1119 (hc1 : Odd 1119) (hc2 : ¬ (1119 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1119 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1120 (hc1 : Odd 1120) (hc2 : ¬ (1120 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1120 :=
  by exact absurd hc1 (by decide)
private theorem exists_1121 (hc1 : Odd 1121) (hc2 : ¬ (1121 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1121 :=
  by exact ⟨1087, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1122 (hc1 : Odd 1122) (hc2 : ¬ (1122 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1122 :=
  by exact absurd hc1 (by decide)
private theorem exists_1123 (hc1 : Odd 1123) (hc2 : ¬ (1123 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1123 :=
  by exact ⟨1091, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1124 (hc1 : Odd 1124) (hc2 : ¬ (1124 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1124 :=
  by exact absurd hc1 (by decide)
private theorem exists_1125 (hc1 : Odd 1125) (hc2 : ¬ (1125 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1125 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1126 (hc1 : Odd 1126) (hc2 : ¬ (1126 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1126 :=
  by exact absurd hc1 (by decide)
private theorem exists_1127 (hc1 : Odd 1127) (hc2 : ¬ (1127 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1127 :=
  by exact ⟨1093, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1128 (hc1 : Odd 1128) (hc2 : ¬ (1128 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1128 :=
  by exact absurd hc1 (by decide)
private theorem exists_1129 (hc1 : Odd 1129) (hc2 : ¬ (1129 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1129 :=
  by exact ⟨1097, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1130 (hc1 : Odd 1130) (hc2 : ¬ (1130 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1130 :=
  by exact absurd hc1 (by decide)
private theorem exists_1131 (hc1 : Odd 1131) (hc2 : ¬ (1131 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1131 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1132 (hc1 : Odd 1132) (hc2 : ¬ (1132 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1132 :=
  by exact absurd hc1 (by decide)
private theorem exists_1133 (hc1 : Odd 1133) (hc2 : ¬ (1133 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1133 :=
  by exact ⟨1117, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1134 (hc1 : Odd 1134) (hc2 : ¬ (1134 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1134 :=
  by exact absurd hc1 (by decide)
private theorem exists_1135 (hc1 : Odd 1135) (hc2 : ¬ (1135 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1135 :=
  by exact ⟨1103, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1136 (hc1 : Odd 1136) (hc2 : ¬ (1136 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1136 :=
  by exact absurd hc1 (by decide)
private theorem exists_1137 (hc1 : Odd 1137) (hc2 : ¬ (1137 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1137 :=
  by exact ⟨1123, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1138 (hc1 : Odd 1138) (hc2 : ¬ (1138 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1138 :=
  by exact absurd hc1 (by decide)
private theorem exists_1139 (hc1 : Odd 1139) (hc2 : ¬ (1139 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1139 :=
  by exact ⟨1123, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1140 (hc1 : Odd 1140) (hc2 : ¬ (1140 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1140 :=
  by exact absurd hc1 (by decide)
private theorem exists_1141 (hc1 : Odd 1141) (hc2 : ¬ (1141 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1141 :=
  by exact ⟨1109, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1142 (hc1 : Odd 1142) (hc2 : ¬ (1142 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1142 :=
  by exact absurd hc1 (by decide)
private theorem exists_1143 (hc1 : Odd 1143) (hc2 : ¬ (1143 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1143 :=
  by exact ⟨1051, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1144 (hc1 : Odd 1144) (hc2 : ¬ (1144 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1144 :=
  by exact absurd hc1 (by decide)
private theorem exists_1145 (hc1 : Odd 1145) (hc2 : ¬ (1145 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1145 :=
  by exact ⟨1129, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1146 (hc1 : Odd 1146) (hc2 : ¬ (1146 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1146 :=
  by exact absurd hc1 (by decide)
private theorem exists_1147 (hc1 : Odd 1147) (hc2 : ¬ (1147 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1147 :=
  by exact ⟨1109, 83, by norm_num, by norm_num, by decide⟩
private theorem exists_1148 (hc1 : Odd 1148) (hc2 : ¬ (1148 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1148 :=
  by exact absurd hc1 (by decide)
private theorem exists_1149 (hc1 : Odd 1149) (hc2 : ¬ (1149 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1149 :=
  by exact ⟨1117, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1150 (hc1 : Odd 1150) (hc2 : ¬ (1150 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1150 :=
  by exact absurd hc1 (by decide)
private theorem exists_1151 (hc1 : Odd 1151) (hc2 : ¬ (1151 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1151 :=
  by exact ⟨1117, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1152 (hc1 : Odd 1152) (hc2 : ¬ (1152 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1152 :=
  by exact absurd hc1 (by decide)
private theorem exists_1153 (hc1 : Odd 1153) (hc2 : ¬ (1153 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1153 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1154 (hc1 : Odd 1154) (hc2 : ¬ (1154 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1154 :=
  by exact absurd hc1 (by decide)
private theorem exists_1155 (hc1 : Odd 1155) (hc2 : ¬ (1155 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1155 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1156 (hc1 : Odd 1156) (hc2 : ¬ (1156 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1156 :=
  by exact absurd hc1 (by decide)
private theorem exists_1157 (hc1 : Odd 1157) (hc2 : ¬ (1157 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1157 :=
  by exact ⟨1123, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1158 (hc1 : Odd 1158) (hc2 : ¬ (1158 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1158 :=
  by exact absurd hc1 (by decide)
private theorem exists_1159 (hc1 : Odd 1159) (hc2 : ¬ (1159 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1159 :=
  by exact ⟨1061, 89, by norm_num, by norm_num, by decide⟩
private theorem exists_1160 (hc1 : Odd 1160) (hc2 : ¬ (1160 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1160 :=
  by exact absurd hc1 (by decide)
private theorem exists_1161 (hc1 : Odd 1161) (hc2 : ¬ (1161 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1161 :=
  by exact ⟨1129, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1162 (hc1 : Odd 1162) (hc2 : ¬ (1162 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1162 :=
  by exact absurd hc1 (by decide)
private theorem exists_1163 (hc1 : Odd 1163) (hc2 : ¬ (1163 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1163 :=
  by exact ⟨1129, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1164 (hc1 : Odd 1164) (hc2 : ¬ (1164 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1164 :=
  by exact absurd hc1 (by decide)
private theorem exists_1165 (hc1 : Odd 1165) (hc2 : ¬ (1165 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1165 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1166 (hc1 : Odd 1166) (hc2 : ¬ (1166 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1166 :=
  by exact absurd hc1 (by decide)
private theorem exists_1167 (hc1 : Odd 1167) (hc2 : ¬ (1167 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1167 :=
  by exact ⟨1153, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1168 (hc1 : Odd 1168) (hc2 : ¬ (1168 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1168 :=
  by exact absurd hc1 (by decide)
private theorem exists_1169 (hc1 : Odd 1169) (hc2 : ¬ (1169 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1169 :=
  by exact ⟨1153, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1170 (hc1 : Odd 1170) (hc2 : ¬ (1170 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1170 :=
  by exact absurd hc1 (by decide)
private theorem exists_1171 (hc1 : Odd 1171) (hc2 : ¬ (1171 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1171 :=
  by exact ⟨1097, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1172 (hc1 : Odd 1172) (hc2 : ¬ (1172 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1172 :=
  by exact absurd hc1 (by decide)
private theorem exists_1173 (hc1 : Odd 1173) (hc2 : ¬ (1173 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1173 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1174 (hc1 : Odd 1174) (hc2 : ¬ (1174 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1174 :=
  by exact absurd hc1 (by decide)
private theorem exists_1175 (hc1 : Odd 1175) (hc2 : ¬ (1175 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1175 :=
  by exact ⟨1063, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1176 (hc1 : Odd 1176) (hc2 : ¬ (1176 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1176 :=
  by exact absurd hc1 (by decide)
private theorem exists_1177 (hc1 : Odd 1177) (hc2 : ¬ (1177 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1177 :=
  by exact ⟨1163, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1178 (hc1 : Odd 1178) (hc2 : ¬ (1178 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1178 :=
  by exact absurd hc1 (by decide)
private theorem exists_1179 (hc1 : Odd 1179) (hc2 : ¬ (1179 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1179 :=
  by exact ⟨1087, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1180 (hc1 : Odd 1180) (hc2 : ¬ (1180 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1180 :=
  by exact absurd hc1 (by decide)
private theorem exists_1181 (hc1 : Odd 1181) (hc2 : ¬ (1181 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1181 :=
  by exact ⟨1069, 211, by norm_num, by norm_num, by decide⟩
private theorem exists_1182 (hc1 : Odd 1182) (hc2 : ¬ (1182 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1182 :=
  by exact absurd hc1 (by decide)
private theorem exists_1183 (hc1 : Odd 1183) (hc2 : ¬ (1183 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1183 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1184 (hc1 : Odd 1184) (hc2 : ¬ (1184 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1184 :=
  by exact absurd hc1 (by decide)
private theorem exists_1185 (hc1 : Odd 1185) (hc2 : ¬ (1185 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1185 :=
  by exact ⟨1153, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1186 (hc1 : Odd 1186) (hc2 : ¬ (1186 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1186 :=
  by exact absurd hc1 (by decide)
private theorem exists_1187 (hc1 : Odd 1187) (hc2 : ¬ (1187 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1187 :=
  by exact ⟨1153, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1188 (hc1 : Odd 1188) (hc2 : ¬ (1188 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1188 :=
  by exact absurd hc1 (by decide)
private theorem exists_1189 (hc1 : Odd 1189) (hc2 : ¬ (1189 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1189 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1190 (hc1 : Odd 1190) (hc2 : ¬ (1190 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1190 :=
  by exact absurd hc1 (by decide)
private theorem exists_1191 (hc1 : Odd 1191) (hc2 : ¬ (1191 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1191 :=
  by exact ⟨1117, 47, by norm_num, by norm_num, by decide⟩
private theorem exists_1192 (hc1 : Odd 1192) (hc2 : ¬ (1192 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1192 :=
  by exact absurd hc1 (by decide)
private theorem exists_1193 (hc1 : Odd 1193) (hc2 : ¬ (1193 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1193 :=
  by exact ⟨1117, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1194 (hc1 : Odd 1194) (hc2 : ¬ (1194 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1194 :=
  by exact absurd hc1 (by decide)
private theorem exists_1195 (hc1 : Odd 1195) (hc2 : ¬ (1195 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1195 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1196 (hc1 : Odd 1196) (hc2 : ¬ (1196 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1196 :=
  by exact absurd hc1 (by decide)
private theorem exists_1197 (hc1 : Odd 1197) (hc2 : ¬ (1197 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1197 :=
  by exact ⟨1163, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1198 (hc1 : Odd 1198) (hc2 : ¬ (1198 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1198 :=
  by exact absurd hc1 (by decide)
private theorem exists_1199 (hc1 : Odd 1199) (hc2 : ¬ (1199 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1199 :=
  by exact ⟨1123, 67, by norm_num, by norm_num, by decide⟩
private theorem exists_1200 (hc1 : Odd 1200) (hc2 : ¬ (1200 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1200 :=
  by exact absurd hc1 (by decide)
private theorem exists_1201 (hc1 : Odd 1201) (hc2 : ¬ (1201 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1201 :=
  by exact ⟨1109, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1202 (hc1 : Odd 1202) (hc2 : ¬ (1202 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1202 :=
  by exact absurd hc1 (by decide)
private theorem exists_1203 (hc1 : Odd 1203) (hc2 : ¬ (1203 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1203 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1204 (hc1 : Odd 1204) (hc2 : ¬ (1204 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1204 :=
  by exact absurd hc1 (by decide)
private theorem exists_1205 (hc1 : Odd 1205) (hc2 : ¬ (1205 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1205 :=
  by exact ⟨1171, 43, by norm_num, by norm_num, by decide⟩
private theorem exists_1206 (hc1 : Odd 1206) (hc2 : ¬ (1206 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1206 :=
  by exact absurd hc1 (by decide)
private theorem exists_1207 (hc1 : Odd 1207) (hc2 : ¬ (1207 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1207 :=
  by exact ⟨1193, 41, by norm_num, by norm_num, by decide⟩
private theorem exists_1208 (hc1 : Odd 1208) (hc2 : ¬ (1208 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1208 :=
  by exact absurd hc1 (by decide)
private theorem exists_1209 (hc1 : Odd 1209) (hc2 : ¬ (1209 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1209 :=
  by exact ⟨1117, 29, by norm_num, by norm_num, by decide⟩
private theorem exists_1210 (hc1 : Odd 1210) (hc2 : ¬ (1210 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1210 :=
  by exact absurd hc1 (by decide)
private theorem exists_1211 (hc1 : Odd 1211) (hc2 : ¬ (1211 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1211 :=
  by exact ⟨1069, 241, by norm_num, by norm_num, by decide⟩
private theorem exists_1212 (hc1 : Odd 1212) (hc2 : ¬ (1212 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1212 :=
  by exact absurd hc1 (by decide)
private theorem exists_1213 (hc1 : Odd 1213) (hc2 : ¬ (1213 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1213 :=
  by exact ⟨1181, 23, by norm_num, by norm_num, by decide⟩
private theorem exists_1214 (hc1 : Odd 1214) (hc2 : ¬ (1214 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1214 :=
  by exact absurd hc1 (by decide)
private theorem exists_1215 (hc1 : Odd 1215) (hc2 : ¬ (1215 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1215 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1216 (hc1 : Odd 1216) (hc2 : ¬ (1216 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1216 :=
  by exact absurd hc1 (by decide)
private theorem exists_1217 (hc1 : Odd 1217) (hc2 : ¬ (1217 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1217 :=
  by exact ⟨1201, 61, by norm_num, by norm_num, by decide⟩
private theorem exists_1218 (hc1 : Odd 1218) (hc2 : ¬ (1218 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1218 :=
  by exact absurd hc1 (by decide)
private theorem exists_1219 (hc1 : Odd 1219) (hc2 : ¬ (1219 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1219 :=
  by exact absurd (by norm_num) hc2
private theorem exists_1220 (hc1 : Odd 1220) (hc2 : ¬ (1220 - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1220 :=
  by exact absurd hc1 (by decide)

private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1071 h0 h1
  · exact exists_1072 h0 h1
  · exact exists_1073 h0 h1
  · exact exists_1074 h0 h1
  · exact exists_1075 h0 h1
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
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1096 h0 h1
  · exact exists_1097 h0 h1
  · exact exists_1098 h0 h1
  · exact exists_1099 h0 h1
  · exact exists_1100 h0 h1
  · exact exists_1101 h0 h1
  · exact exists_1102 h0 h1
  · exact exists_1103 h0 h1
  · exact exists_1104 h0 h1
  · exact exists_1105 h0 h1
  · exact exists_1106 h0 h1
  · exact exists_1107 h0 h1
  · exact exists_1108 h0 h1
  · exact exists_1109 h0 h1
  · exact exists_1110 h0 h1
  · exact exists_1111 h0 h1
  · exact exists_1112 h0 h1
  · exact exists_1113 h0 h1
  · exact exists_1114 h0 h1
  · exact exists_1115 h0 h1
  · exact exists_1116 h0 h1
  · exact exists_1117 h0 h1
  · exact exists_1118 h0 h1
  · exact exists_1119 h0 h1
  · exact exists_1120 h0 h1
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1121 h0 h1
  · exact exists_1122 h0 h1
  · exact exists_1123 h0 h1
  · exact exists_1124 h0 h1
  · exact exists_1125 h0 h1
  · exact exists_1126 h0 h1
  · exact exists_1127 h0 h1
  · exact exists_1128 h0 h1
  · exact exists_1129 h0 h1
  · exact exists_1130 h0 h1
  · exact exists_1131 h0 h1
  · exact exists_1132 h0 h1
  · exact exists_1133 h0 h1
  · exact exists_1134 h0 h1
  · exact exists_1135 h0 h1
  · exact exists_1136 h0 h1
  · exact exists_1137 h0 h1
  · exact exists_1138 h0 h1
  · exact exists_1139 h0 h1
  · exact exists_1140 h0 h1
  · exact exists_1141 h0 h1
  · exact exists_1142 h0 h1
  · exact exists_1143 h0 h1
  · exact exists_1144 h0 h1
  · exact exists_1145 h0 h1
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1146 h0 h1
  · exact exists_1147 h0 h1
  · exact exists_1148 h0 h1
  · exact exists_1149 h0 h1
  · exact exists_1150 h0 h1
  · exact exists_1151 h0 h1
  · exact exists_1152 h0 h1
  · exact exists_1153 h0 h1
  · exact exists_1154 h0 h1
  · exact exists_1155 h0 h1
  · exact exists_1156 h0 h1
  · exact exists_1157 h0 h1
  · exact exists_1158 h0 h1
  · exact exists_1159 h0 h1
  · exact exists_1160 h0 h1
  · exact exists_1161 h0 h1
  · exact exists_1162 h0 h1
  · exact exists_1163 h0 h1
  · exact exists_1164 h0 h1
  · exact exists_1165 h0 h1
  · exact exists_1166 h0 h1
  · exact exists_1167 h0 h1
  · exact exists_1168 h0 h1
  · exact exists_1169 h0 h1
  · exact exists_1170 h0 h1
private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1171 h0 h1
  · exact exists_1172 h0 h1
  · exact exists_1173 h0 h1
  · exact exists_1174 h0 h1
  · exact exists_1175 h0 h1
  · exact exists_1176 h0 h1
  · exact exists_1177 h0 h1
  · exact exists_1178 h0 h1
  · exact exists_1179 h0 h1
  · exact exists_1180 h0 h1
  · exact exists_1181 h0 h1
  · exact exists_1182 h0 h1
  · exact exists_1183 h0 h1
  · exact exists_1184 h0 h1
  · exact exists_1185 h0 h1
  · exact exists_1186 h0 h1
  · exact exists_1187 h0 h1
  · exact exists_1188 h0 h1
  · exact exists_1189 h0 h1
  · exact exists_1190 h0 h1
  · exact exists_1191 h0 h1
  · exact exists_1192 h0 h1
  · exact exists_1193 h0 h1
  · exact exists_1194 h0 h1
  · exact exists_1195 h0 h1
private theorem block_1196_1220 (n : ℕ) (hlo : 1196 ≤ n) (hhi : n ≤ 1220) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1196 h0 h1
  · exact exists_1197 h0 h1
  · exact exists_1198 h0 h1
  · exact exists_1199 h0 h1
  · exact exists_1200 h0 h1
  · exact exists_1201 h0 h1
  · exact exists_1202 h0 h1
  · exact exists_1203 h0 h1
  · exact exists_1204 h0 h1
  · exact exists_1205 h0 h1
  · exact exists_1206 h0 h1
  · exact exists_1207 h0 h1
  · exact exists_1208 h0 h1
  · exact exists_1209 h0 h1
  · exact exists_1210 h0 h1
  · exact exists_1211 h0 h1
  · exact exists_1212 h0 h1
  · exact exists_1213 h0 h1
  · exact exists_1214 h0 h1
  · exact exists_1215 h0 h1
  · exact exists_1216 h0 h1
  · exact exists_1217 h0 h1
  · exact exists_1218 h0 h1
  · exact exists_1219 h0 h1
  · exact exists_1220 h0 h1

private theorem of_range (n : ℕ) (hlo : 1071 ≤ n) (hN : n ≤ 1220) (h0 : Odd n) (h1 : ¬ (n - 2).Prime) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  rcases Nat.lt_or_ge n 1096 with h1096 | h1096
  · exact block_1071_1095 n hlo (Nat.lt_succ_iff.mp h1096) h0 h1
  rcases Nat.lt_or_ge n 1121 with h1121 | h1121
  · exact block_1096_1120 n h1096 (Nat.lt_succ_iff.mp h1121) h0 h1
  rcases Nat.lt_or_ge n 1146 with h1146 | h1146
  · exact block_1121_1145 n h1121 (Nat.lt_succ_iff.mp h1146) h0 h1
  rcases Nat.lt_or_ge n 1171 with h1171 | h1171
  · exact block_1146_1170 n h1146 (Nat.lt_succ_iff.mp h1171) h0 h1
  rcases Nat.lt_or_ge n 1196 with h1196 | h1196
  · exact block_1171_1195 n h1171 (Nat.lt_succ_iff.mp h1196) h0 h1
  exact block_1196_1220 n h1196 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1070 < n → n ≤ 1220 → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1220 < n → Odd n → ¬ (n - 2).Prime → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1071 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1220
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a391563_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

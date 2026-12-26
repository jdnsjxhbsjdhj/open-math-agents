import OMAReductions.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a391563.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1220 (cases in [1071, 1220]). -/

namespace OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1071 (hc1 : Even 1071) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1071 :=
  by exact absurd hc1 (by decide)
private theorem exists_1072 (hc1 : Even 1072) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1072 :=
  by exact ⟨1069, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1073 (hc1 : Even 1073) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1073 :=
  by exact absurd hc1 (by decide)
private theorem exists_1074 (hc1 : Even 1074) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1074 :=
  by exact ⟨1069, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1075 (hc1 : Even 1075) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1075 :=
  by exact absurd hc1 (by decide)
private theorem exists_1076 (hc1 : Even 1076) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1076 :=
  by exact ⟨1069, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1077 (hc1 : Even 1077) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1077 :=
  by exact absurd hc1 (by decide)
private theorem exists_1078 (hc1 : Even 1078) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1078 :=
  by exact ⟨983, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_1079 (hc1 : Even 1079) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1079 :=
  by exact absurd hc1 (by decide)
private theorem exists_1080 (hc1 : Even 1080) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1080 :=
  by exact ⟨1069, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1081 (hc1 : Even 1081) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1081 :=
  by exact absurd hc1 (by decide)
private theorem exists_1082 (hc1 : Even 1082) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1082 :=
  by exact ⟨1051, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1083 (hc1 : Even 1083) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1083 :=
  by exact absurd hc1 (by decide)
private theorem exists_1084 (hc1 : Even 1084) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1084 :=
  by exact ⟨1013, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1085 (hc1 : Even 1085) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1085 :=
  by exact absurd hc1 (by decide)
private theorem exists_1086 (hc1 : Even 1086) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1086 :=
  by exact ⟨1013, 37, by norm_num, by norm_num, by decide⟩
private theorem exists_1087 (hc1 : Even 1087) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1087 :=
  by exact absurd hc1 (by decide)
private theorem exists_1088 (hc1 : Even 1088) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1088 :=
  by exact ⟨997, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1089 (hc1 : Even 1089) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1089 :=
  by exact absurd hc1 (by decide)
private theorem exists_1090 (hc1 : Even 1090) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1090 :=
  by exact ⟨1087, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1091 (hc1 : Even 1091) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1091 :=
  by exact absurd hc1 (by decide)
private theorem exists_1092 (hc1 : Even 1092) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1092 :=
  by exact ⟨1087, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1093 (hc1 : Even 1093) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1093 :=
  by exact absurd hc1 (by decide)
private theorem exists_1094 (hc1 : Even 1094) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1094 :=
  by exact ⟨1091, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1095 (hc1 : Even 1095) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1095 :=
  by exact absurd hc1 (by decide)
private theorem exists_1096 (hc1 : Even 1096) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1096 :=
  by exact ⟨1093, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1097 (hc1 : Even 1097) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1097 :=
  by exact absurd hc1 (by decide)
private theorem exists_1098 (hc1 : Even 1098) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1098 :=
  by exact ⟨1093, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1099 (hc1 : Even 1099) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1099 :=
  by exact absurd hc1 (by decide)
private theorem exists_1100 (hc1 : Even 1100) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1100 :=
  by exact ⟨1097, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1101 (hc1 : Even 1101) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1101 :=
  by exact absurd hc1 (by decide)
private theorem exists_1102 (hc1 : Even 1102) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1102 :=
  by exact ⟨1097, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1103 (hc1 : Even 1103) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1103 :=
  by exact absurd hc1 (by decide)
private theorem exists_1104 (hc1 : Even 1104) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1104 :=
  by exact ⟨1097, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1105 (hc1 : Even 1105) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1105 :=
  by exact absurd hc1 (by decide)
private theorem exists_1106 (hc1 : Even 1106) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1106 :=
  by exact ⟨1103, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1107 (hc1 : Even 1107) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1107 :=
  by exact absurd hc1 (by decide)
private theorem exists_1108 (hc1 : Even 1108) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1108 :=
  by exact ⟨1103, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1109 (hc1 : Even 1109) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1109 :=
  by exact absurd hc1 (by decide)
private theorem exists_1110 (hc1 : Even 1110) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1110 :=
  by exact ⟨1103, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1111 (hc1 : Even 1111) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1111 :=
  by exact absurd hc1 (by decide)
private theorem exists_1112 (hc1 : Even 1112) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1112 :=
  by exact ⟨1109, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1113 (hc1 : Even 1113) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1113 :=
  by exact absurd hc1 (by decide)
private theorem exists_1114 (hc1 : Even 1114) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1114 :=
  by exact ⟨1109, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1115 (hc1 : Even 1115) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1115 :=
  by exact absurd hc1 (by decide)
private theorem exists_1116 (hc1 : Even 1116) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1116 :=
  by exact ⟨1109, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1117 (hc1 : Even 1117) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1117 :=
  by exact absurd hc1 (by decide)
private theorem exists_1118 (hc1 : Even 1118) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1118 :=
  by exact ⟨1087, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1119 (hc1 : Even 1119) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1119 :=
  by exact absurd hc1 (by decide)
private theorem exists_1120 (hc1 : Even 1120) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1120 :=
  by exact ⟨1117, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1121 (hc1 : Even 1121) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1121 :=
  by exact absurd hc1 (by decide)
private theorem exists_1122 (hc1 : Even 1122) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1122 :=
  by exact ⟨1117, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1123 (hc1 : Even 1123) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1123 :=
  by exact absurd hc1 (by decide)
private theorem exists_1124 (hc1 : Even 1124) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1124 :=
  by exact ⟨1117, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1125 (hc1 : Even 1125) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1125 :=
  by exact absurd hc1 (by decide)
private theorem exists_1126 (hc1 : Even 1126) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1126 :=
  by exact ⟨1123, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1127 (hc1 : Even 1127) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1127 :=
  by exact absurd hc1 (by decide)
private theorem exists_1128 (hc1 : Even 1128) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1128 :=
  by exact ⟨1123, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1129 (hc1 : Even 1129) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1129 :=
  by exact absurd hc1 (by decide)
private theorem exists_1130 (hc1 : Even 1130) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1130 :=
  by exact ⟨1123, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1131 (hc1 : Even 1131) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1131 :=
  by exact absurd hc1 (by decide)
private theorem exists_1132 (hc1 : Even 1132) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1132 :=
  by exact ⟨1129, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1133 (hc1 : Even 1133) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1133 :=
  by exact absurd hc1 (by decide)
private theorem exists_1134 (hc1 : Even 1134) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1134 :=
  by exact ⟨1129, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1135 (hc1 : Even 1135) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1135 :=
  by exact absurd hc1 (by decide)
private theorem exists_1136 (hc1 : Even 1136) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1136 :=
  by exact ⟨1129, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1137 (hc1 : Even 1137) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1137 :=
  by exact absurd hc1 (by decide)
private theorem exists_1138 (hc1 : Even 1138) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1138 :=
  by exact ⟨1103, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1139 (hc1 : Even 1139) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1139 :=
  by exact absurd hc1 (by decide)
private theorem exists_1140 (hc1 : Even 1140) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1140 :=
  by exact ⟨1129, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1141 (hc1 : Even 1141) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1141 :=
  by exact absurd hc1 (by decide)
private theorem exists_1142 (hc1 : Even 1142) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1142 :=
  by exact ⟨1051, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1143 (hc1 : Even 1143) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1143 :=
  by exact absurd hc1 (by decide)
private theorem exists_1144 (hc1 : Even 1144) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1144 :=
  by exact ⟨1109, 53, by norm_num, by norm_num, by decide⟩
private theorem exists_1145 (hc1 : Even 1145) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1145 :=
  by exact absurd hc1 (by decide)
private theorem exists_1146 (hc1 : Even 1146) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1146 :=
  by exact ⟨1051, 59, by norm_num, by norm_num, by decide⟩
private theorem exists_1147 (hc1 : Even 1147) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1147 :=
  by exact absurd hc1 (by decide)
private theorem exists_1148 (hc1 : Even 1148) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1148 :=
  by exact ⟨1117, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1149 (hc1 : Even 1149) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1149 :=
  by exact absurd hc1 (by decide)
private theorem exists_1150 (hc1 : Even 1150) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1150 :=
  by exact ⟨1049, 101, by norm_num, by norm_num, by decide⟩
private theorem exists_1151 (hc1 : Even 1151) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1151 :=
  by exact absurd hc1 (by decide)
private theorem exists_1152 (hc1 : Even 1152) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1152 :=
  by exact ⟨1061, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1153 (hc1 : Even 1153) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1153 :=
  by exact absurd hc1 (by decide)
private theorem exists_1154 (hc1 : Even 1154) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1154 :=
  by exact ⟨1151, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1155 (hc1 : Even 1155) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1155 :=
  by exact absurd hc1 (by decide)
private theorem exists_1156 (hc1 : Even 1156) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1156 :=
  by exact ⟨1153, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1157 (hc1 : Even 1157) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1157 :=
  by exact absurd hc1 (by decide)
private theorem exists_1158 (hc1 : Even 1158) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1158 :=
  by exact ⟨1153, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1159 (hc1 : Even 1159) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1159 :=
  by exact absurd hc1 (by decide)
private theorem exists_1160 (hc1 : Even 1160) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1160 :=
  by exact ⟨1153, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1161 (hc1 : Even 1161) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1161 :=
  by exact absurd hc1 (by decide)
private theorem exists_1162 (hc1 : Even 1162) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1162 :=
  by exact ⟨1151, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1163 (hc1 : Even 1163) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1163 :=
  by exact absurd hc1 (by decide)
private theorem exists_1164 (hc1 : Even 1164) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1164 :=
  by exact ⟨1153, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1165 (hc1 : Even 1165) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1165 :=
  by exact absurd hc1 (by decide)
private theorem exists_1166 (hc1 : Even 1166) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1166 :=
  by exact ⟨1163, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1167 (hc1 : Even 1167) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1167 :=
  by exact absurd hc1 (by decide)
private theorem exists_1168 (hc1 : Even 1168) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1168 :=
  by exact ⟨1163, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1169 (hc1 : Even 1169) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1169 :=
  by exact absurd hc1 (by decide)
private theorem exists_1170 (hc1 : Even 1170) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1170 :=
  by exact ⟨1163, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1171 (hc1 : Even 1171) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1171 :=
  by exact absurd hc1 (by decide)
private theorem exists_1172 (hc1 : Even 1172) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1172 :=
  by exact ⟨1093, 97, by norm_num, by norm_num, by decide⟩
private theorem exists_1173 (hc1 : Even 1173) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1173 :=
  by exact absurd hc1 (by decide)
private theorem exists_1174 (hc1 : Even 1174) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1174 :=
  by exact ⟨1171, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1175 (hc1 : Even 1175) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1175 :=
  by exact absurd hc1 (by decide)
private theorem exists_1176 (hc1 : Even 1176) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1176 :=
  by exact ⟨1171, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1177 (hc1 : Even 1177) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1177 :=
  by exact absurd hc1 (by decide)
private theorem exists_1178 (hc1 : Even 1178) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1178 :=
  by exact ⟨1171, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1179 (hc1 : Even 1179) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1179 :=
  by exact absurd hc1 (by decide)
private theorem exists_1180 (hc1 : Even 1180) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1180 :=
  by exact ⟨1109, 17, by norm_num, by norm_num, by decide⟩
private theorem exists_1181 (hc1 : Even 1181) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1181 :=
  by exact absurd hc1 (by decide)
private theorem exists_1182 (hc1 : Even 1182) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1182 :=
  by exact ⟨1171, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1183 (hc1 : Even 1183) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1183 :=
  by exact absurd hc1 (by decide)
private theorem exists_1184 (hc1 : Even 1184) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1184 :=
  by exact ⟨1181, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1185 (hc1 : Even 1185) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1185 :=
  by exact absurd hc1 (by decide)
private theorem exists_1186 (hc1 : Even 1186) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1186 :=
  by exact ⟨1181, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1187 (hc1 : Even 1187) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1187 :=
  by exact absurd hc1 (by decide)
private theorem exists_1188 (hc1 : Even 1188) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1188 :=
  by exact ⟨1181, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1189 (hc1 : Even 1189) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1189 :=
  by exact absurd hc1 (by decide)
private theorem exists_1190 (hc1 : Even 1190) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1190 :=
  by exact ⟨1187, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1191 (hc1 : Even 1191) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1191 :=
  by exact absurd hc1 (by decide)
private theorem exists_1192 (hc1 : Even 1192) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1192 :=
  by exact ⟨1187, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1193 (hc1 : Even 1193) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1193 :=
  by exact absurd hc1 (by decide)
private theorem exists_1194 (hc1 : Even 1194) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1194 :=
  by exact ⟨1187, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1195 (hc1 : Even 1195) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1195 :=
  by exact absurd hc1 (by decide)
private theorem exists_1196 (hc1 : Even 1196) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1196 :=
  by exact ⟨1193, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1197 (hc1 : Even 1197) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1197 :=
  by exact absurd hc1 (by decide)
private theorem exists_1198 (hc1 : Even 1198) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1198 :=
  by exact ⟨1193, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1199 (hc1 : Even 1199) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1199 :=
  by exact absurd hc1 (by decide)
private theorem exists_1200 (hc1 : Even 1200) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1200 :=
  by exact ⟨1193, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1201 (hc1 : Even 1201) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1201 :=
  by exact absurd hc1 (by decide)
private theorem exists_1202 (hc1 : Even 1202) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1202 :=
  by exact ⟨1171, 13, by norm_num, by norm_num, by decide⟩
private theorem exists_1203 (hc1 : Even 1203) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1203 :=
  by exact absurd hc1 (by decide)
private theorem exists_1204 (hc1 : Even 1204) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1204 :=
  by exact ⟨1201, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1205 (hc1 : Even 1205) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1205 :=
  by exact absurd hc1 (by decide)
private theorem exists_1206 (hc1 : Even 1206) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1206 :=
  by exact ⟨1201, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1207 (hc1 : Even 1207) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1207 :=
  by exact absurd hc1 (by decide)
private theorem exists_1208 (hc1 : Even 1208) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1208 :=
  by exact ⟨1201, 7, by norm_num, by norm_num, by decide⟩
private theorem exists_1209 (hc1 : Even 1209) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1209 :=
  by exact absurd hc1 (by decide)
private theorem exists_1210 (hc1 : Even 1210) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1210 :=
  by exact ⟨1193, 71, by norm_num, by norm_num, by decide⟩
private theorem exists_1211 (hc1 : Even 1211) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1211 :=
  by exact absurd hc1 (by decide)
private theorem exists_1212 (hc1 : Even 1212) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1212 :=
  by exact ⟨1201, 11, by norm_num, by norm_num, by decide⟩
private theorem exists_1213 (hc1 : Even 1213) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1213 :=
  by exact absurd hc1 (by decide)
private theorem exists_1214 (hc1 : Even 1214) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1214 :=
  by exact ⟨1123, 19, by norm_num, by norm_num, by decide⟩
private theorem exists_1215 (hc1 : Even 1215) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1215 :=
  by exact absurd hc1 (by decide)
private theorem exists_1216 (hc1 : Even 1216) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1216 :=
  by exact ⟨1213, 3, by norm_num, by norm_num, by decide⟩
private theorem exists_1217 (hc1 : Even 1217) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1217 :=
  by exact absurd hc1 (by decide)
private theorem exists_1218 (hc1 : Even 1218) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1218 :=
  by exact ⟨1213, 5, by norm_num, by norm_num, by decide⟩
private theorem exists_1219 (hc1 : Even 1219) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1219 :=
  by exact absurd hc1 (by decide)
private theorem exists_1220 (hc1 : Even 1220) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = 1220 :=
  by exact ⟨1217, 3, by norm_num, by norm_num, by decide⟩

private theorem block_1071_1095 (n : ℕ) (hlo : 1071 ≤ n) (hhi : n ≤ 1095) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1071 h0
  · exact exists_1072 h0
  · exact exists_1073 h0
  · exact exists_1074 h0
  · exact exists_1075 h0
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
private theorem block_1096_1120 (n : ℕ) (hlo : 1096 ≤ n) (hhi : n ≤ 1120) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1096 h0
  · exact exists_1097 h0
  · exact exists_1098 h0
  · exact exists_1099 h0
  · exact exists_1100 h0
  · exact exists_1101 h0
  · exact exists_1102 h0
  · exact exists_1103 h0
  · exact exists_1104 h0
  · exact exists_1105 h0
  · exact exists_1106 h0
  · exact exists_1107 h0
  · exact exists_1108 h0
  · exact exists_1109 h0
  · exact exists_1110 h0
  · exact exists_1111 h0
  · exact exists_1112 h0
  · exact exists_1113 h0
  · exact exists_1114 h0
  · exact exists_1115 h0
  · exact exists_1116 h0
  · exact exists_1117 h0
  · exact exists_1118 h0
  · exact exists_1119 h0
  · exact exists_1120 h0
private theorem block_1121_1145 (n : ℕ) (hlo : 1121 ≤ n) (hhi : n ≤ 1145) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
  · exact exists_1126 h0
  · exact exists_1127 h0
  · exact exists_1128 h0
  · exact exists_1129 h0
  · exact exists_1130 h0
  · exact exists_1131 h0
  · exact exists_1132 h0
  · exact exists_1133 h0
  · exact exists_1134 h0
  · exact exists_1135 h0
  · exact exists_1136 h0
  · exact exists_1137 h0
  · exact exists_1138 h0
  · exact exists_1139 h0
  · exact exists_1140 h0
  · exact exists_1141 h0
  · exact exists_1142 h0
  · exact exists_1143 h0
  · exact exists_1144 h0
  · exact exists_1145 h0
private theorem block_1146_1170 (n : ℕ) (hlo : 1146 ≤ n) (hhi : n ≤ 1170) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
  · exact exists_1151 h0
  · exact exists_1152 h0
  · exact exists_1153 h0
  · exact exists_1154 h0
  · exact exists_1155 h0
  · exact exists_1156 h0
  · exact exists_1157 h0
  · exact exists_1158 h0
  · exact exists_1159 h0
  · exact exists_1160 h0
  · exact exists_1161 h0
  · exact exists_1162 h0
  · exact exists_1163 h0
  · exact exists_1164 h0
  · exact exists_1165 h0
  · exact exists_1166 h0
  · exact exists_1167 h0
  · exact exists_1168 h0
  · exact exists_1169 h0
  · exact exists_1170 h0
private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
  · exact exists_1176 h0
  · exact exists_1177 h0
  · exact exists_1178 h0
  · exact exists_1179 h0
  · exact exists_1180 h0
  · exact exists_1181 h0
  · exact exists_1182 h0
  · exact exists_1183 h0
  · exact exists_1184 h0
  · exact exists_1185 h0
  · exact exists_1186 h0
  · exact exists_1187 h0
  · exact exists_1188 h0
  · exact exists_1189 h0
  · exact exists_1190 h0
  · exact exists_1191 h0
  · exact exists_1192 h0
  · exact exists_1193 h0
  · exact exists_1194 h0
  · exact exists_1195 h0
private theorem block_1196_1220 (n : ℕ) (hlo : 1196 ≤ n) (hhi : n ≤ 1220) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
  interval_cases n
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
  · exact exists_1201 h0
  · exact exists_1202 h0
  · exact exists_1203 h0
  · exact exists_1204 h0
  · exact exists_1205 h0
  · exact exists_1206 h0
  · exact exists_1207 h0
  · exact exists_1208 h0
  · exact exists_1209 h0
  · exact exists_1210 h0
  · exact exists_1211 h0
  · exact exists_1212 h0
  · exact exists_1213 h0
  · exact exists_1214 h0
  · exact exists_1215 h0
  · exact exists_1216 h0
  · exact exists_1217 h0
  · exact exists_1218 h0
  · exact exists_1219 h0
  · exact exists_1220 h0

private theorem of_range (n : ℕ) (hlo : 1071 ≤ n) (hN : n ≤ 1220) (h0 : Even n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n := by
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

def H1 : Prop := ∀ n : ℕ, 1070 < n → n ≤ 1220 → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

def H2 : Prop := ∀ n : ℕ, 1220 < n → Even n → ∃ p r : ℕ, p.Prime ∧ r.Prime ∧
      p + Nat.ofDigits 10 (Nat.digits 10 r).reverse = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1071 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1220
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a391563_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (he : Even 1101) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1101 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1101 + 2 ∧ (p ≠ q ∨ (1101 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1102 (he : Even 1102) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1102 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1102 + 2 ∧ (p ≠ q ∨ (1102 + 1).Prime)) :=
  Or.inl ⟨3, 2203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1103 (he : Even 1103) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1103 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1103 + 2 ∧ (p ≠ q ∨ (1103 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1104 (he : Even 1104) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1104 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1104 + 2 ∧ (p ≠ q ∨ (1104 + 1).Prime)) :=
  Or.inl ⟨3, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1105 (he : Even 1105) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1105 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1105 + 2 ∧ (p ≠ q ∨ (1105 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1106 (he : Even 1106) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1106 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1106 + 2 ∧ (p ≠ q ∨ (1106 + 1).Prime)) :=
  Or.inl ⟨7, 2207, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1107 (he : Even 1107) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1107 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1107 + 2 ∧ (p ≠ q ∨ (1107 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1108 (he : Even 1108) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1108 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1108 + 2 ∧ (p ≠ q ∨ (1108 + 1).Prime)) :=
  Or.inl ⟨5, 2213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1109 (he : Even 1109) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1109 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1109 + 2 ∧ (p ≠ q ∨ (1109 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1110 (he : Even 1110) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1110 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1110 + 2 ∧ (p ≠ q ∨ (1110 + 1).Prime)) :=
  Or.inl ⟨19, 2203, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1111 (he : Even 1111) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1111 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1111 + 2 ∧ (p ≠ q ∨ (1111 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1112 (he : Even 1112) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1112 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1112 + 2 ∧ (p ≠ q ∨ (1112 + 1).Prime)) :=
  Or.inl ⟨5, 2221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1113 (he : Even 1113) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1113 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1113 + 2 ∧ (p ≠ q ∨ (1113 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1114 (he : Even 1114) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1114 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1114 + 2 ∧ (p ≠ q ∨ (1114 + 1).Prime)) :=
  Or.inl ⟨17, 2213, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1115 (he : Even 1115) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1115 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1115 + 2 ∧ (p ≠ q ∨ (1115 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1116 (he : Even 1116) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1116 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1116 + 2 ∧ (p ≠ q ∨ (1116 + 1).Prime)) :=
  Or.inl ⟨13, 2221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1117 (he : Even 1117) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1117 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1117 + 2 ∧ (p ≠ q ∨ (1117 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1118 (he : Even 1118) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1118 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1118 + 2 ∧ (p ≠ q ∨ (1118 + 1).Prime)) :=
  Or.inl ⟨17, 2221, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1119 (he : Even 1119) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1119 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1119 + 2 ∧ (p ≠ q ∨ (1119 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1120 (he : Even 1120) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1120 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1120 + 2 ∧ (p ≠ q ∨ (1120 + 1).Prime)) :=
  Or.inl ⟨3, 2239, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1121 (he : Even 1121) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1121 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1121 + 2 ∧ (p ≠ q ∨ (1121 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1122 (he : Even 1122) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1122 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1122 + 2 ∧ (p ≠ q ∨ (1122 + 1).Prime)) :=
  Or.inl ⟨3, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1123 (he : Even 1123) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1123 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1123 + 2 ∧ (p ≠ q ∨ (1123 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1124 (he : Even 1124) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1124 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1124 + 2 ∧ (p ≠ q ∨ (1124 + 1).Prime)) :=
  Or.inl ⟨7, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1125 (he : Even 1125) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1125 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1125 + 2 ∧ (p ≠ q ∨ (1125 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1126 (he : Even 1126) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1126 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1126 + 2 ∧ (p ≠ q ∨ (1126 + 1).Prime)) :=
  Or.inl ⟨3, 2251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1127 (he : Even 1127) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1127 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1127 + 2 ∧ (p ≠ q ∨ (1127 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1128 (he : Even 1128) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1128 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1128 + 2 ∧ (p ≠ q ∨ (1128 + 1).Prime)) :=
  Or.inl ⟨7, 2251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1129 (he : Even 1129) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1129 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1129 + 2 ∧ (p ≠ q ∨ (1129 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1130 (he : Even 1130) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1130 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1130 + 2 ∧ (p ≠ q ∨ (1130 + 1).Prime)) :=
  Or.inl ⟨11, 2251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1131 (he : Even 1131) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1131 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1131 + 2 ∧ (p ≠ q ∨ (1131 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1132 (he : Even 1132) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1132 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1132 + 2 ∧ (p ≠ q ∨ (1132 + 1).Prime)) :=
  Or.inl ⟨23, 2243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1133 (he : Even 1133) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1133 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1133 + 2 ∧ (p ≠ q ∨ (1133 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1134 (he : Even 1134) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1134 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1134 + 2 ∧ (p ≠ q ∨ (1134 + 1).Prime)) :=
  Or.inl ⟨3, 2267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1135 (he : Even 1135) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1135 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1135 + 2 ∧ (p ≠ q ∨ (1135 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1136 (he : Even 1136) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1136 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1136 + 2 ∧ (p ≠ q ∨ (1136 + 1).Prime)) :=
  Or.inl ⟨5, 2269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1137 (he : Even 1137) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1137 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1137 + 2 ∧ (p ≠ q ∨ (1137 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1138 (he : Even 1138) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1138 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1138 + 2 ∧ (p ≠ q ∨ (1138 + 1).Prime)) :=
  Or.inl ⟨5, 2273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1139 (he : Even 1139) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1139 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1139 + 2 ∧ (p ≠ q ∨ (1139 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1140 (he : Even 1140) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1140 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1140 + 2 ∧ (p ≠ q ∨ (1140 + 1).Prime)) :=
  Or.inl ⟨13, 2269, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1141 (he : Even 1141) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1141 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1141 + 2 ∧ (p ≠ q ∨ (1141 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1142 (he : Even 1142) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1142 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1142 + 2 ∧ (p ≠ q ∨ (1142 + 1).Prime)) :=
  Or.inl ⟨5, 2281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1143 (he : Even 1143) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1143 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1143 + 2 ∧ (p ≠ q ∨ (1143 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1144 (he : Even 1144) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1144 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1144 + 2 ∧ (p ≠ q ∨ (1144 + 1).Prime)) :=
  Or.inl ⟨3, 2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1145 (he : Even 1145) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1145 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1145 + 2 ∧ (p ≠ q ∨ (1145 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1146 (he : Even 1146) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1146 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1146 + 2 ∧ (p ≠ q ∨ (1146 + 1).Prime)) :=
  Or.inl ⟨7, 2287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1147 (he : Even 1147) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1147 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1147 + 2 ∧ (p ≠ q ∨ (1147 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1148 (he : Even 1148) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1148 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1148 + 2 ∧ (p ≠ q ∨ (1148 + 1).Prime)) :=
  Or.inl ⟨5, 2293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1149 (he : Even 1149) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1149 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1149 + 2 ∧ (p ≠ q ∨ (1149 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1150 (he : Even 1150) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1150 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1150 + 2 ∧ (p ≠ q ∨ (1150 + 1).Prime)) :=
  Or.inl ⟨5, 2297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1151 (he : Even 1151) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1151 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1151 + 2 ∧ (p ≠ q ∨ (1151 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1152 (he : Even 1152) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1152 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1152 + 2 ∧ (p ≠ q ∨ (1152 + 1).Prime)) :=
  Or.inl ⟨13, 2293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 (he : Even 1153) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1153 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1153 + 2 ∧ (p ≠ q ∨ (1153 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1154 (he : Even 1154) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1154 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1154 + 2 ∧ (p ≠ q ∨ (1154 + 1).Prime)) :=
  Or.inl ⟨13, 2297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (he : Even 1155) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1155 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1155 + 2 ∧ (p ≠ q ∨ (1155 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1156 (he : Even 1156) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1156 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1156 + 2 ∧ (p ≠ q ∨ (1156 + 1).Prime)) :=
  Or.inl ⟨3, 2311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (he : Even 1157) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1157 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1157 + 2 ∧ (p ≠ q ∨ (1157 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1158 (he : Even 1158) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1158 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1158 + 2 ∧ (p ≠ q ∨ (1158 + 1).Prime)) :=
  Or.inl ⟨7, 2311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (he : Even 1159) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1159 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1159 + 2 ∧ (p ≠ q ∨ (1159 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1160 (he : Even 1160) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1160 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1160 + 2 ∧ (p ≠ q ∨ (1160 + 1).Prime)) :=
  Or.inl ⟨11, 2311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (he : Even 1161) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1161 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1161 + 2 ∧ (p ≠ q ∨ (1161 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1162 (he : Even 1162) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1162 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1162 + 2 ∧ (p ≠ q ∨ (1162 + 1).Prime)) :=
  Or.inl ⟨17, 2309, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (he : Even 1163) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1163 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1163 + 2 ∧ (p ≠ q ∨ (1163 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1164 (he : Even 1164) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1164 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1164 + 2 ∧ (p ≠ q ∨ (1164 + 1).Prime)) :=
  Or.inl ⟨19, 2311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (he : Even 1165) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1165 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1165 + 2 ∧ (p ≠ q ∨ (1165 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1166 (he : Even 1166) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1166 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1166 + 2 ∧ (p ≠ q ∨ (1166 + 1).Prime)) :=
  Or.inl ⟨23, 2311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (he : Even 1167) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1167 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1167 + 2 ∧ (p ≠ q ∨ (1167 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1168 (he : Even 1168) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1168 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1168 + 2 ∧ (p ≠ q ∨ (1168 + 1).Prime)) :=
  Or.inl ⟨5, 2333, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (he : Even 1169) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1169 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1169 + 2 ∧ (p ≠ q ∨ (1169 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1170 (he : Even 1170) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1170 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1170 + 2 ∧ (p ≠ q ∨ (1170 + 1).Prime)) :=
  Or.inl ⟨3, 2339, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (he : Even 1171) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1171 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1171 + 2 ∧ (p ≠ q ∨ (1171 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1172 (he : Even 1172) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1172 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1172 + 2 ∧ (p ≠ q ∨ (1172 + 1).Prime)) :=
  Or.inl ⟨5, 2341, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 (he : Even 1173) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1173 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1173 + 2 ∧ (p ≠ q ∨ (1173 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1174 (he : Even 1174) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1174 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1174 + 2 ∧ (p ≠ q ∨ (1174 + 1).Prime)) :=
  Or.inl ⟨3, 2347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 (he : Even 1175) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1175 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1175 + 2 ∧ (p ≠ q ∨ (1175 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1176 (he : Even 1176) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1176 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1176 + 2 ∧ (p ≠ q ∨ (1176 + 1).Prime)) :=
  Or.inl ⟨3, 2351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 (he : Even 1177) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1177 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1177 + 2 ∧ (p ≠ q ∨ (1177 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1178 (he : Even 1178) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1178 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1178 + 2 ∧ (p ≠ q ∨ (1178 + 1).Prime)) :=
  Or.inl ⟨7, 2351, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 (he : Even 1179) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1179 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1179 + 2 ∧ (p ≠ q ∨ (1179 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1180 (he : Even 1180) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1180 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1180 + 2 ∧ (p ≠ q ∨ (1180 + 1).Prime)) :=
  Or.inl ⟨5, 2357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 (he : Even 1181) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1181 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1181 + 2 ∧ (p ≠ q ∨ (1181 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1182 (he : Even 1182) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1182 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1182 + 2 ∧ (p ≠ q ∨ (1182 + 1).Prime)) :=
  Or.inl ⟨19, 2347, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 (he : Even 1183) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1183 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1183 + 2 ∧ (p ≠ q ∨ (1183 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1184 (he : Even 1184) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1184 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1184 + 2 ∧ (p ≠ q ∨ (1184 + 1).Prime)) :=
  Or.inl ⟨13, 2357, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 (he : Even 1185) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1185 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1185 + 2 ∧ (p ≠ q ∨ (1185 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1186 (he : Even 1186) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1186 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1186 + 2 ∧ (p ≠ q ∨ (1186 + 1).Prime)) :=
  Or.inl ⟨3, 2371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 (he : Even 1187) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1187 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1187 + 2 ∧ (p ≠ q ∨ (1187 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1188 (he : Even 1188) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1188 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1188 + 2 ∧ (p ≠ q ∨ (1188 + 1).Prime)) :=
  Or.inl ⟨7, 2371, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 (he : Even 1189) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1189 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1189 + 2 ∧ (p ≠ q ∨ (1189 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1190 (he : Even 1190) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1190 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1190 + 2 ∧ (p ≠ q ∨ (1190 + 1).Prime)) :=
  Or.inl ⟨5, 2377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 (he : Even 1191) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1191 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1191 + 2 ∧ (p ≠ q ∨ (1191 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1192 (he : Even 1192) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1192 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1192 + 2 ∧ (p ≠ q ∨ (1192 + 1).Prime)) :=
  Or.inl ⟨3, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 (he : Even 1193) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1193 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1193 + 2 ∧ (p ≠ q ∨ (1193 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1194 (he : Even 1194) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1194 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1194 + 2 ∧ (p ≠ q ∨ (1194 + 1).Prime)) :=
  Or.inl ⟨7, 2383, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 (he : Even 1195) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1195 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1195 + 2 ∧ (p ≠ q ∨ (1195 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1196 (he : Even 1196) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1196 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1196 + 2 ∧ (p ≠ q ∨ (1196 + 1).Prime)) :=
  Or.inl ⟨5, 2389, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 (he : Even 1197) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1197 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1197 + 2 ∧ (p ≠ q ∨ (1197 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1198 (he : Even 1198) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1198 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1198 + 2 ∧ (p ≠ q ∨ (1198 + 1).Prime)) :=
  Or.inl ⟨5, 2393, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 (he : Even 1199) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1199 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1199 + 2 ∧ (p ≠ q ∨ (1199 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1200 (he : Even 1200) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1200 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1200 + 2 ∧ (p ≠ q ∨ (1200 + 1).Prime)) :=
  Or.inl ⟨3, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 (he : Even 1201) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1201 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1201 + 2 ∧ (p ≠ q ∨ (1201 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1202 (he : Even 1202) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1202 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1202 + 2 ∧ (p ≠ q ∨ (1202 + 1).Prime)) :=
  Or.inl ⟨7, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 (he : Even 1203) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1203 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1203 + 2 ∧ (p ≠ q ∨ (1203 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1204 (he : Even 1204) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1204 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1204 + 2 ∧ (p ≠ q ∨ (1204 + 1).Prime)) :=
  Or.inl ⟨11, 2399, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1205 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1205 + 2 ∧ (p ≠ q ∨ (1205 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1206 (he : Even 1206) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1206 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1206 + 2 ∧ (p ≠ q ∨ (1206 + 1).Prime)) :=
  Or.inl ⟨3, 2411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 (he : Even 1207) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1207 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1207 + 2 ∧ (p ≠ q ∨ (1207 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1208 (he : Even 1208) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1208 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1208 + 2 ∧ (p ≠ q ∨ (1208 + 1).Prime)) :=
  Or.inl ⟨7, 2411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1209 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1209 + 2 ∧ (p ≠ q ∨ (1209 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1210 (he : Even 1210) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1210 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1210 + 2 ∧ (p ≠ q ∨ (1210 + 1).Prime)) :=
  Or.inl ⟨5, 2417, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 (he : Even 1211) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1211 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1211 + 2 ∧ (p ≠ q ∨ (1211 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1212 (he : Even 1212) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1212 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1212 + 2 ∧ (p ≠ q ∨ (1212 + 1).Prime)) :=
  Or.inl ⟨3, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (he : Even 1213) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1213 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1213 + 2 ∧ (p ≠ q ∨ (1213 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1214 (he : Even 1214) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1214 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1214 + 2 ∧ (p ≠ q ∨ (1214 + 1).Prime)) :=
  Or.inl ⟨7, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 (he : Even 1215) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1215 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1215 + 2 ∧ (p ≠ q ∨ (1215 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1216 (he : Even 1216) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1216 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1216 + 2 ∧ (p ≠ q ∨ (1216 + 1).Prime)) :=
  Or.inl ⟨11, 2423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1217 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1217 + 2 ∧ (p ≠ q ∨ (1217 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1218 (he : Even 1218) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1218 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1218 + 2 ∧ (p ≠ q ∨ (1218 + 1).Prime)) :=
  Or.inl ⟨61, 2377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 (he : Even 1219) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1219 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1219 + 2 ∧ (p ≠ q ∨ (1219 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1220 (he : Even 1220) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1220 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1220 + 2 ∧ (p ≠ q ∨ (1220 + 1).Prime)) :=
  Or.inl ⟨5, 2437, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1221 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1221 + 2 ∧ (p ≠ q ∨ (1221 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1222 (he : Even 1222) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1222 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1222 + 2 ∧ (p ≠ q ∨ (1222 + 1).Prime)) :=
  Or.inl ⟨5, 2441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 (he : Even 1223) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1223 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1223 + 2 ∧ (p ≠ q ∨ (1223 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1224 (he : Even 1224) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1224 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1224 + 2 ∧ (p ≠ q ∨ (1224 + 1).Prime)) :=
  Or.inl ⟨3, 2447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (he : Even 1225) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1225 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1225 + 2 ∧ (p ≠ q ∨ (1225 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1226 (he : Even 1226) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1226 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1226 + 2 ∧ (p ≠ q ∨ (1226 + 1).Prime)) :=
  Or.inl ⟨7, 2447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 (he : Even 1227) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1227 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1227 + 2 ∧ (p ≠ q ∨ (1227 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1228 (he : Even 1228) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1228 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1228 + 2 ∧ (p ≠ q ∨ (1228 + 1).Prime)) :=
  Or.inl ⟨11, 2447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1229 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1229 + 2 ∧ (p ≠ q ∨ (1229 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1230 (he : Even 1230) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1230 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1230 + 2 ∧ (p ≠ q ∨ (1230 + 1).Prime)) :=
  Or.inl ⟨3, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 (he : Even 1231) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1231 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1231 + 2 ∧ (p ≠ q ∨ (1231 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1232 (he : Even 1232) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1232 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1232 + 2 ∧ (p ≠ q ∨ (1232 + 1).Prime)) :=
  Or.inl ⟨7, 2459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1233 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1233 + 2 ∧ (p ≠ q ∨ (1233 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1234 (he : Even 1234) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1234 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1234 + 2 ∧ (p ≠ q ∨ (1234 + 1).Prime)) :=
  Or.inl ⟨3, 2467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 (he : Even 1235) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1235 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1235 + 2 ∧ (p ≠ q ∨ (1235 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1236 (he : Even 1236) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1236 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1236 + 2 ∧ (p ≠ q ∨ (1236 + 1).Prime)) :=
  Or.inl ⟨7, 2467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1237 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1237 + 2 ∧ (p ≠ q ∨ (1237 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1238 (he : Even 1238) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1238 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1238 + 2 ∧ (p ≠ q ∨ (1238 + 1).Prime)) :=
  Or.inl ⟨5, 2473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (he : Even 1239) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1239 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1239 + 2 ∧ (p ≠ q ∨ (1239 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1240 (he : Even 1240) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1240 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1240 + 2 ∧ (p ≠ q ∨ (1240 + 1).Prime)) :=
  Or.inl ⟨5, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1241 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1241 + 2 ∧ (p ≠ q ∨ (1241 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1242 (he : Even 1242) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1242 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1242 + 2 ∧ (p ≠ q ∨ (1242 + 1).Prime)) :=
  Or.inl ⟨13, 2473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 (he : Even 1243) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1243 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1243 + 2 ∧ (p ≠ q ∨ (1243 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1244 (he : Even 1244) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1244 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1244 + 2 ∧ (p ≠ q ∨ (1244 + 1).Prime)) :=
  Or.inl ⟨13, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1245 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1245 + 2 ∧ (p ≠ q ∨ (1245 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1246 (he : Even 1246) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1246 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1246 + 2 ∧ (p ≠ q ∨ (1246 + 1).Prime)) :=
  Or.inl ⟨17, 2477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (he : Even 1247) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1247 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1247 + 2 ∧ (p ≠ q ∨ (1247 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1248 (he : Even 1248) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1248 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1248 + 2 ∧ (p ≠ q ∨ (1248 + 1).Prime)) :=
  Or.inl ⟨31, 2467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1249 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1249 + 2 ∧ (p ≠ q ∨ (1249 + 1).Prime)) :=
  absurd he (by decide)
private theorem exists_1250 (he : Even 1250) : (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * 1250 + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = 1250 + 2 ∧ (p ≠ q ∨ (1250 + 1).Prime)) :=
  Or.inl ⟨29, 2473, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_1121 h0
  · exact exists_1122 h0
  · exact exists_1123 h0
  · exact exists_1124 h0
  · exact exists_1125 h0
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_1146 h0
  · exact exists_1147 h0
  · exact exists_1148 h0
  · exact exists_1149 h0
  · exact exists_1150 h0
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_1171 h0
  · exact exists_1172 h0
  · exact exists_1173 h0
  · exact exists_1174 h0
  · exact exists_1175 h0
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_1196 h0
  · exact exists_1197 h0
  · exact exists_1198 h0
  · exact exists_1199 h0
  · exact exists_1200 h0
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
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
  · exact exists_1221 h0
  · exact exists_1222 h0
  · exact exists_1223 h0
  · exact exists_1224 h0
  · exact exists_1225 h0
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  interval_cases n
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
  · exact exists_1230 h0
  · exact exists_1231 h0
  · exact exists_1232 h0
  · exact exists_1233 h0
  · exact exists_1234 h0
  · exact exists_1235 h0
  · exact exists_1236 h0
  · exact exists_1237 h0
  · exact exists_1238 h0
  · exact exists_1239 h0
  · exact exists_1240 h0
  · exact exists_1241 h0
  · exact exists_1242 h0
  · exact exists_1243 h0
  · exact exists_1244 h0
  · exact exists_1245 h0
  · exact exists_1246 h0
  · exact exists_1247 h0
  · exact exists_1248 h0
  · exact exists_1249 h0
  · exact exists_1250 h0

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : Even n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime)) := by
  rcases Nat.lt_or_ge n 1126 with h1126 | h1126
  · exact block_1101_1125 n hlo (Nat.lt_succ_iff.mp h1126) h0
  rcases Nat.lt_or_ge n 1151 with h1151 | h1151
  · exact block_1126_1150 n h1126 (Nat.lt_succ_iff.mp h1151) h0
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n h1151 (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  exact block_1226_1250 n h1226 hN h0

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

def H2 : Prop := ∀ n : ℕ, 1250 < n → Even n → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p + q = 2 * n + 2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n + 2 ∧ (p ≠ q ∨ (n + 1).Prime))

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306513_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

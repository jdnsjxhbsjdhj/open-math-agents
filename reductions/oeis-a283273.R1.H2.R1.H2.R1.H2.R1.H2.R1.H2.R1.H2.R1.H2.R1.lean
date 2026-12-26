import OMAReductions.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a283273.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 (hr : 1101 % 8 = 2 ∨ 1101 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1101 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1102 (hr : 1102 % 8 = 2 ∨ 1102 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1102 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨25, (-21 : ℤ), 6, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1103 (hr : 1103 % 8 = 2 ∨ 1103 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1103 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1104 (hr : 1104 % 8 = 2 ∨ 1104 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1104 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1105 (hr : 1105 % 8 = 2 ∨ 1105 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1105 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1106 (hr : 1106 % 8 = 2 ∨ 1106 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1106 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-24 : ℤ), 23, 1, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1107 (hr : 1107 % 8 = 2 ∨ 1107 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1107 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1108 (hr : 1108 % 8 = 2 ∨ 1108 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1108 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1109 (hr : 1109 % 8 = 2 ∨ 1109 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1109 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1110 (hr : 1110 % 8 = 2 ∨ 1110 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1110 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨25, 22, 1, by norm_num, (-6 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1111 (hr : 1111 % 8 = 2 ∨ 1111 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1111 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1112 (hr : 1112 % 8 = 2 ∨ 1112 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1112 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1113 (hr : 1113 % 8 = 2 ∨ 1113 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1113 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1114 (hr : 1114 % 8 = 2 ∨ 1114 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1114 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-31 : ℤ), 12, 3, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1115 (hr : 1115 % 8 = 2 ∨ 1115 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1115 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1116 (hr : 1116 % 8 = 2 ∨ 1116 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1116 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1117 (hr : 1117 % 8 = 2 ∨ 1117 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1117 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1118 (hr : 1118 % 8 = 2 ∨ 1118 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1118 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨33, 5, 2, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1119 (hr : 1119 % 8 = 2 ∨ 1119 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1119 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1120 (hr : 1120 % 8 = 2 ∨ 1120 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1120 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1121 (hr : 1121 % 8 = 2 ∨ 1121 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1121 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1122 (hr : 1122 % 8 = 2 ∨ 1122 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1122 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-29 : ℤ), 16, 5, by norm_num, (-3 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1123 (hr : 1123 % 8 = 2 ∨ 1123 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1123 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1124 (hr : 1124 % 8 = 2 ∨ 1124 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1124 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1125 (hr : 1125 % 8 = 2 ∨ 1125 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1125 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1126 (hr : 1126 % 8 = 2 ∨ 1126 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1126 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-26 : ℤ), 21, 3, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1127 (hr : 1127 % 8 = 2 ∨ 1127 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1127 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1128 (hr : 1128 % 8 = 2 ∨ 1128 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1128 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1129 (hr : 1129 % 8 = 2 ∨ 1129 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1129 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1130 (hr : 1130 % 8 = 2 ∨ 1130 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1130 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-13 : ℤ), 31, 0, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1131 (hr : 1131 % 8 = 2 ∨ 1131 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1131 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1132 (hr : 1132 % 8 = 2 ∨ 1132 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1132 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1133 (hr : 1133 % 8 = 2 ∨ 1133 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1133 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1134 (hr : 1134 % 8 = 2 ∨ 1134 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1134 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-31 : ℤ), 13, 2, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1135 (hr : 1135 % 8 = 2 ∨ 1135 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1135 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1136 (hr : 1136 % 8 = 2 ∨ 1136 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1136 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1137 (hr : 1137 % 8 = 2 ∨ 1137 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1137 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1138 (hr : 1138 % 8 = 2 ∨ 1138 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1138 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨3, (-27 : ℤ), 20, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1139 (hr : 1139 % 8 = 2 ∨ 1139 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1139 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1140 (hr : 1140 % 8 = 2 ∨ 1140 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1140 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1141 (hr : 1141 % 8 = 2 ∨ 1141 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1141 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1142 (hr : 1142 % 8 = 2 ∨ 1142 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1142 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨33, (-7 : ℤ), 2, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1143 (hr : 1143 % 8 = 2 ∨ 1143 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1143 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1144 (hr : 1144 % 8 = 2 ∨ 1144 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1144 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1145 (hr : 1145 % 8 = 2 ∨ 1145 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1145 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1146 (hr : 1146 % 8 = 2 ∨ 1146 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1146 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, (-16 : ℤ), 7, by norm_num, (-3 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1147 (hr : 1147 % 8 = 2 ∨ 1147 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1147 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1148 (hr : 1148 % 8 = 2 ∨ 1148 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1148 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1149 (hr : 1149 % 8 = 2 ∨ 1149 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1149 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1150 (hr : 1150 % 8 = 2 ∨ 1150 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1150 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨33, (-6 : ℤ), 5, by norm_num, (-6 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1151 (hr : 1151 % 8 = 2 ∨ 1151 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1151 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1152 (hr : 1152 % 8 = 2 ∨ 1152 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1152 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1153 (hr : 1153 % 8 = 2 ∨ 1153 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1153 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1154 (hr : 1154 % 8 = 2 ∨ 1154 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1154 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-20 : ℤ), 27, 5, by norm_num, (-7 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1155 (hr : 1155 % 8 = 2 ∨ 1155 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1155 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1156 (hr : 1156 % 8 = 2 ∨ 1156 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1156 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1157 (hr : 1157 % 8 = 2 ∨ 1157 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1157 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1158 (hr : 1158 % 8 = 2 ∨ 1158 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1158 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-31 : ℤ), 14, 1, by norm_num, 0, Or.inl (by norm_num)⟩
private theorem exists_1159 (hr : 1159 % 8 = 2 ∨ 1159 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1159 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1160 (hr : 1160 % 8 = 2 ∨ 1160 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1160 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1161 (hr : 1161 % 8 = 2 ∨ 1161 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1161 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1162 (hr : 1162 % 8 = 2 ∨ 1162 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1162 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨19, (-24 : ℤ), 15, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1163 (hr : 1163 % 8 = 2 ∨ 1163 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1163 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1164 (hr : 1164 % 8 = 2 ∨ 1164 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1164 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1165 (hr : 1165 % 8 = 2 ∨ 1165 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1165 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1166 (hr : 1166 % 8 = 2 ∨ 1166 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1166 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨29, 17, 6, by norm_num, (-9 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1167 (hr : 1167 % 8 = 2 ∨ 1167 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1167 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1168 (hr : 1168 % 8 = 2 ∨ 1168 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1168 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1169 (hr : 1169 % 8 = 2 ∨ 1169 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1169 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1170 (hr : 1170 % 8 = 2 ∨ 1170 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1170 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-28 : ℤ), 19, 5, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1171 (hr : 1171 % 8 = 2 ∨ 1171 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1171 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1172 (hr : 1172 % 8 = 2 ∨ 1172 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1172 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1173 (hr : 1173 % 8 = 2 ∨ 1173 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1173 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1174 (hr : 1174 % 8 = 2 ∨ 1174 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1174 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨9, 33, 2, by norm_num, (-9 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1175 (hr : 1175 % 8 = 2 ∨ 1175 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1175 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1176 (hr : 1176 % 8 = 2 ∨ 1176 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1176 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1177 (hr : 1177 % 8 = 2 ∨ 1177 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1177 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1178 (hr : 1178 % 8 = 2 ∨ 1178 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1178 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨33, 8, 5, by norm_num, (-8 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1179 (hr : 1179 % 8 = 2 ∨ 1179 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1179 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1180 (hr : 1180 % 8 = 2 ∨ 1180 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1180 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1181 (hr : 1181 % 8 = 2 ∨ 1181 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1181 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1182 (hr : 1182 % 8 = 2 ∨ 1182 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1182 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨31, (-14 : ℤ), 5, by norm_num, (-3 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1183 (hr : 1183 % 8 = 2 ∨ 1183 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1183 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1184 (hr : 1184 % 8 = 2 ∨ 1184 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1184 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1185 (hr : 1185 % 8 = 2 ∨ 1185 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1185 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1186 (hr : 1186 % 8 = 2 ∨ 1186 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1186 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨31, (-15 : ℤ), 0, by norm_num, (-1 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1187 (hr : 1187 % 8 = 2 ∨ 1187 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1187 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1188 (hr : 1188 % 8 = 2 ∨ 1188 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1188 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1189 (hr : 1189 % 8 = 2 ∨ 1189 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1189 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1190 (hr : 1190 % 8 = 2 ∨ 1190 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1190 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨33, (-10 : ℤ), 1, by norm_num, (-4 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1191 (hr : 1191 % 8 = 2 ∨ 1191 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1191 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1192 (hr : 1192 % 8 = 2 ∨ 1192 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1192 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1193 (hr : 1193 % 8 = 2 ∨ 1193 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1193 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1194 (hr : 1194 % 8 = 2 ∨ 1194 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1194 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨32, (-13 : ℤ), 1, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1195 (hr : 1195 % 8 = 2 ∨ 1195 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1195 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1196 (hr : 1196 % 8 = 2 ∨ 1196 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1196 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1197 (hr : 1197 % 8 = 2 ∨ 1197 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1197 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1198 (hr : 1198 % 8 = 2 ∨ 1198 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1198 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨21, 26, 9, by norm_num, (-10 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1199 (hr : 1199 % 8 = 2 ∨ 1199 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1199 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1200 (hr : 1200 % 8 = 2 ∨ 1200 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1200 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1201 (hr : 1201 % 8 = 2 ∨ 1201 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1201 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1202 (hr : 1202 % 8 = 2 ∨ 1202 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1202 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-29 : ℤ), 19, 0, by norm_num, (-3 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1203 (hr : 1203 % 8 = 2 ∨ 1203 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1203 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1204 (hr : 1204 % 8 = 2 ∨ 1204 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1204 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1205 (hr : 1205 % 8 = 2 ∨ 1205 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1205 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1206 (hr : 1206 % 8 = 2 ∨ 1206 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1206 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-23 : ℤ), 26, 1, by norm_num, (-4 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1207 (hr : 1207 % 8 = 2 ∨ 1207 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1207 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1208 (hr : 1208 % 8 = 2 ∨ 1208 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1208 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1209 (hr : 1209 % 8 = 2 ∨ 1209 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1209 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1210 (hr : 1210 % 8 = 2 ∨ 1210 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1210 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-25 : ℤ), 24, 3, by norm_num, (-4 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1211 (hr : 1211 % 8 = 2 ∨ 1211 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1211 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1212 (hr : 1212 % 8 = 2 ∨ 1212 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1212 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1213 (hr : 1213 % 8 = 2 ∨ 1213 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1213 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1214 (hr : 1214 % 8 = 2 ∨ 1214 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1214 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨26, 23, 3, by norm_num, (-9 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1215 (hr : 1215 % 8 = 2 ∨ 1215 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1215 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1216 (hr : 1216 % 8 = 2 ∨ 1216 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1216 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1217 (hr : 1217 % 8 = 2 ∨ 1217 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1217 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1218 (hr : 1218 % 8 = 2 ∨ 1218 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1218 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-31 : ℤ), 16, 1, by norm_num, (-2 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1219 (hr : 1219 % 8 = 2 ∨ 1219 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1219 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1220 (hr : 1220 % 8 = 2 ∨ 1220 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1220 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1221 (hr : 1221 % 8 = 2 ∨ 1221 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1221 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1222 (hr : 1222 % 8 = 2 ∨ 1222 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1222 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-31 : ℤ), (-6 : ℤ), 15, by norm_num, (-1 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1223 (hr : 1223 % 8 = 2 ∨ 1223 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1223 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1224 (hr : 1224 % 8 = 2 ∨ 1224 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1224 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1225 (hr : 1225 % 8 = 2 ∨ 1225 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1225 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1226 (hr : 1226 % 8 = 2 ∨ 1226 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1226 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨31, 16, 3, by norm_num, (-6 : ℤ), Or.inr (by norm_num)⟩
private theorem exists_1227 (hr : 1227 % 8 = 2 ∨ 1227 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1227 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1228 (hr : 1228 % 8 = 2 ∨ 1228 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1228 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1229 (hr : 1229 % 8 = 2 ∨ 1229 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1229 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1230 (hr : 1230 % 8 = 2 ∨ 1230 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1230 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-31 : ℤ), 13, 10, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1231 (hr : 1231 % 8 = 2 ∨ 1231 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1231 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1232 (hr : 1232 % 8 = 2 ∨ 1232 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1232 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1233 (hr : 1233 % 8 = 2 ∨ 1233 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1233 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1234 (hr : 1234 % 8 = 2 ∨ 1234 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1234 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨12, 33, 1, by norm_num, (-9 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1235 (hr : 1235 % 8 = 2 ∨ 1235 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1235 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1236 (hr : 1236 % 8 = 2 ∨ 1236 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1236 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1237 (hr : 1237 % 8 = 2 ∨ 1237 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1237 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1238 (hr : 1238 % 8 = 2 ∨ 1238 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1238 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨2, 35, 3, by norm_num, (-9 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1239 (hr : 1239 % 8 = 2 ∨ 1239 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1239 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1240 (hr : 1240 % 8 = 2 ∨ 1240 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1240 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1241 (hr : 1241 % 8 = 2 ∨ 1241 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1241 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1242 (hr : 1242 % 8 = 2 ∨ 1242 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1242 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨20, 29, 1, by norm_num, (-9 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1243 (hr : 1243 % 8 = 2 ∨ 1243 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1243 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1244 (hr : 1244 % 8 = 2 ∨ 1244 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1244 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1245 (hr : 1245 % 8 = 2 ∨ 1245 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1245 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1246 (hr : 1246 % 8 = 2 ∨ 1246 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1246 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨34, (-9 : ℤ), 3, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩
private theorem exists_1247 (hr : 1247 % 8 = 2 ∨ 1247 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1247 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1248 (hr : 1248 % 8 = 2 ∨ 1248 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1248 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1249 (hr : 1249 % 8 = 2 ∨ 1249 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1249 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  by omega
private theorem exists_1250 (hr : 1250 % 8 = 2 ∨ 1250 % 8 = 6) : ∃ (x y : ℤ) (z : ℕ), (1250 : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 :=
  ⟨(-25 : ℤ), 25, 0, by norm_num, (-5 : ℤ), Or.inl (by norm_num)⟩

private theorem block_1101_1125 (n : ℕ) (hlo : 1101 ≤ n) (hhi : n ≤ 1125) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_1126_1150 (n : ℕ) (hlo : 1126 ≤ n) (hhi : n ≤ 1150) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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

private theorem of_range (n : ℕ) (hlo : 1101 ≤ n) (hN : n ≤ 1250) (h0 : n % 8 = 2 ∨ n % 8 = 6) :
    ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2 := by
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

def H1 : Prop := ∀ n : ℕ, 1100 < n → n ≤ 1250 → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

def H2 : Prop := ∀ n : ℕ, 1250 < n → n % 8 = 2 ∨ n % 8 = 6 → ∃ (x y : ℤ) (z : ℕ), (n : ℤ) = x ^ 2 + y ^ 2 + (z : ℤ) ^ 2 ∧ ∃ t : ℤ, x + 2 * y + 3 * z = t ^ 2 ∨ x + 2 * y + 3 * z = 2 * t ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1101 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1250
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a283273_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

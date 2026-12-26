import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of OeisA110835.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at x = 1250 (cases in [1101, 1250]). -/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1101 : ∃ p : ℕ, p.Prime ∧ 1101 < p ∧ p ≤ 1101 + (1101).sqrt + 3 + 3 * (2 * (1101).sqrt + 3).sqrt := by
  refine ⟨1103, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1101).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1101).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1101)])
  omega
private theorem exists_1102 : ∃ p : ℕ, p.Prime ∧ 1102 < p ∧ p ≤ 1102 + (1102).sqrt + 3 + 3 * (2 * (1102).sqrt + 3).sqrt := by
  refine ⟨1103, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1102).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1102).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1102)])
  omega
private theorem exists_1103 : ∃ p : ℕ, p.Prime ∧ 1103 < p ∧ p ≤ 1103 + (1103).sqrt + 3 + 3 * (2 * (1103).sqrt + 3).sqrt := by
  refine ⟨1109, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1103).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1103).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1103)])
  omega
private theorem exists_1104 : ∃ p : ℕ, p.Prime ∧ 1104 < p ∧ p ≤ 1104 + (1104).sqrt + 3 + 3 * (2 * (1104).sqrt + 3).sqrt := by
  refine ⟨1109, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1104).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1104).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1104)])
  omega
private theorem exists_1105 : ∃ p : ℕ, p.Prime ∧ 1105 < p ∧ p ≤ 1105 + (1105).sqrt + 3 + 3 * (2 * (1105).sqrt + 3).sqrt := by
  refine ⟨1109, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1105).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1105).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1105)])
  omega
private theorem exists_1106 : ∃ p : ℕ, p.Prime ∧ 1106 < p ∧ p ≤ 1106 + (1106).sqrt + 3 + 3 * (2 * (1106).sqrt + 3).sqrt := by
  refine ⟨1109, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1106).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1106).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1106)])
  omega
private theorem exists_1107 : ∃ p : ℕ, p.Prime ∧ 1107 < p ∧ p ≤ 1107 + (1107).sqrt + 3 + 3 * (2 * (1107).sqrt + 3).sqrt := by
  refine ⟨1109, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1107).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1107).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1107)])
  omega
private theorem exists_1108 : ∃ p : ℕ, p.Prime ∧ 1108 < p ∧ p ≤ 1108 + (1108).sqrt + 3 + 3 * (2 * (1108).sqrt + 3).sqrt := by
  refine ⟨1109, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1108).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1108).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1108)])
  omega
private theorem exists_1109 : ∃ p : ℕ, p.Prime ∧ 1109 < p ∧ p ≤ 1109 + (1109).sqrt + 3 + 3 * (2 * (1109).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1109).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1109).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1109)])
  omega
private theorem exists_1110 : ∃ p : ℕ, p.Prime ∧ 1110 < p ∧ p ≤ 1110 + (1110).sqrt + 3 + 3 * (2 * (1110).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1110).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1110).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1110)])
  omega
private theorem exists_1111 : ∃ p : ℕ, p.Prime ∧ 1111 < p ∧ p ≤ 1111 + (1111).sqrt + 3 + 3 * (2 * (1111).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1111).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1111).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1111)])
  omega
private theorem exists_1112 : ∃ p : ℕ, p.Prime ∧ 1112 < p ∧ p ≤ 1112 + (1112).sqrt + 3 + 3 * (2 * (1112).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1112).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1112).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1112)])
  omega
private theorem exists_1113 : ∃ p : ℕ, p.Prime ∧ 1113 < p ∧ p ≤ 1113 + (1113).sqrt + 3 + 3 * (2 * (1113).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1113).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1113).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1113)])
  omega
private theorem exists_1114 : ∃ p : ℕ, p.Prime ∧ 1114 < p ∧ p ≤ 1114 + (1114).sqrt + 3 + 3 * (2 * (1114).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1114).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1114).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1114)])
  omega
private theorem exists_1115 : ∃ p : ℕ, p.Prime ∧ 1115 < p ∧ p ≤ 1115 + (1115).sqrt + 3 + 3 * (2 * (1115).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1115).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1115).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1115)])
  omega
private theorem exists_1116 : ∃ p : ℕ, p.Prime ∧ 1116 < p ∧ p ≤ 1116 + (1116).sqrt + 3 + 3 * (2 * (1116).sqrt + 3).sqrt := by
  refine ⟨1117, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1116).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1116).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1116)])
  omega
private theorem exists_1117 : ∃ p : ℕ, p.Prime ∧ 1117 < p ∧ p ≤ 1117 + (1117).sqrt + 3 + 3 * (2 * (1117).sqrt + 3).sqrt := by
  refine ⟨1123, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1117).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1117).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1117)])
  omega
private theorem exists_1118 : ∃ p : ℕ, p.Prime ∧ 1118 < p ∧ p ≤ 1118 + (1118).sqrt + 3 + 3 * (2 * (1118).sqrt + 3).sqrt := by
  refine ⟨1123, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1118).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1118).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1118)])
  omega
private theorem exists_1119 : ∃ p : ℕ, p.Prime ∧ 1119 < p ∧ p ≤ 1119 + (1119).sqrt + 3 + 3 * (2 * (1119).sqrt + 3).sqrt := by
  refine ⟨1123, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1119).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1119).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1119)])
  omega
private theorem exists_1120 : ∃ p : ℕ, p.Prime ∧ 1120 < p ∧ p ≤ 1120 + (1120).sqrt + 3 + 3 * (2 * (1120).sqrt + 3).sqrt := by
  refine ⟨1123, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1120).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1120).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1120)])
  omega
private theorem exists_1121 : ∃ p : ℕ, p.Prime ∧ 1121 < p ∧ p ≤ 1121 + (1121).sqrt + 3 + 3 * (2 * (1121).sqrt + 3).sqrt := by
  refine ⟨1123, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1121).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1121).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1121)])
  omega
private theorem exists_1122 : ∃ p : ℕ, p.Prime ∧ 1122 < p ∧ p ≤ 1122 + (1122).sqrt + 3 + 3 * (2 * (1122).sqrt + 3).sqrt := by
  refine ⟨1123, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1122).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1122).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1122)])
  omega
private theorem exists_1123 : ∃ p : ℕ, p.Prime ∧ 1123 < p ∧ p ≤ 1123 + (1123).sqrt + 3 + 3 * (2 * (1123).sqrt + 3).sqrt := by
  refine ⟨1129, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1123).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1123).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1123)])
  omega
private theorem exists_1124 : ∃ p : ℕ, p.Prime ∧ 1124 < p ∧ p ≤ 1124 + (1124).sqrt + 3 + 3 * (2 * (1124).sqrt + 3).sqrt := by
  refine ⟨1129, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1124).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1124).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1124)])
  omega
private theorem exists_1125 : ∃ p : ℕ, p.Prime ∧ 1125 < p ∧ p ≤ 1125 + (1125).sqrt + 3 + 3 * (2 * (1125).sqrt + 3).sqrt := by
  refine ⟨1129, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1125).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1125).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1125)])
  omega
private theorem exists_1126 : ∃ p : ℕ, p.Prime ∧ 1126 < p ∧ p ≤ 1126 + (1126).sqrt + 3 + 3 * (2 * (1126).sqrt + 3).sqrt := by
  refine ⟨1129, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1126).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1126).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1126)])
  omega
private theorem exists_1127 : ∃ p : ℕ, p.Prime ∧ 1127 < p ∧ p ≤ 1127 + (1127).sqrt + 3 + 3 * (2 * (1127).sqrt + 3).sqrt := by
  refine ⟨1129, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1127).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1127).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1127)])
  omega
private theorem exists_1128 : ∃ p : ℕ, p.Prime ∧ 1128 < p ∧ p ≤ 1128 + (1128).sqrt + 3 + 3 * (2 * (1128).sqrt + 3).sqrt := by
  refine ⟨1129, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1128).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1128).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1128)])
  omega
private theorem exists_1129 : ∃ p : ℕ, p.Prime ∧ 1129 < p ∧ p ≤ 1129 + (1129).sqrt + 3 + 3 * (2 * (1129).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1129).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1129).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1129)])
  omega
private theorem exists_1130 : ∃ p : ℕ, p.Prime ∧ 1130 < p ∧ p ≤ 1130 + (1130).sqrt + 3 + 3 * (2 * (1130).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1130).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1130).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1130)])
  omega
private theorem exists_1131 : ∃ p : ℕ, p.Prime ∧ 1131 < p ∧ p ≤ 1131 + (1131).sqrt + 3 + 3 * (2 * (1131).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1131).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1131).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1131)])
  omega
private theorem exists_1132 : ∃ p : ℕ, p.Prime ∧ 1132 < p ∧ p ≤ 1132 + (1132).sqrt + 3 + 3 * (2 * (1132).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1132).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1132).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1132)])
  omega
private theorem exists_1133 : ∃ p : ℕ, p.Prime ∧ 1133 < p ∧ p ≤ 1133 + (1133).sqrt + 3 + 3 * (2 * (1133).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1133).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1133).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1133)])
  omega
private theorem exists_1134 : ∃ p : ℕ, p.Prime ∧ 1134 < p ∧ p ≤ 1134 + (1134).sqrt + 3 + 3 * (2 * (1134).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1134).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1134).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1134)])
  omega
private theorem exists_1135 : ∃ p : ℕ, p.Prime ∧ 1135 < p ∧ p ≤ 1135 + (1135).sqrt + 3 + 3 * (2 * (1135).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1135).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1135).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1135)])
  omega
private theorem exists_1136 : ∃ p : ℕ, p.Prime ∧ 1136 < p ∧ p ≤ 1136 + (1136).sqrt + 3 + 3 * (2 * (1136).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1136).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1136).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1136)])
  omega
private theorem exists_1137 : ∃ p : ℕ, p.Prime ∧ 1137 < p ∧ p ≤ 1137 + (1137).sqrt + 3 + 3 * (2 * (1137).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1137).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1137).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1137)])
  omega
private theorem exists_1138 : ∃ p : ℕ, p.Prime ∧ 1138 < p ∧ p ≤ 1138 + (1138).sqrt + 3 + 3 * (2 * (1138).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1138).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1138).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1138)])
  omega
private theorem exists_1139 : ∃ p : ℕ, p.Prime ∧ 1139 < p ∧ p ≤ 1139 + (1139).sqrt + 3 + 3 * (2 * (1139).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1139).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1139).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1139)])
  omega
private theorem exists_1140 : ∃ p : ℕ, p.Prime ∧ 1140 < p ∧ p ≤ 1140 + (1140).sqrt + 3 + 3 * (2 * (1140).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1140).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1140).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1140)])
  omega
private theorem exists_1141 : ∃ p : ℕ, p.Prime ∧ 1141 < p ∧ p ≤ 1141 + (1141).sqrt + 3 + 3 * (2 * (1141).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1141).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1141).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1141)])
  omega
private theorem exists_1142 : ∃ p : ℕ, p.Prime ∧ 1142 < p ∧ p ≤ 1142 + (1142).sqrt + 3 + 3 * (2 * (1142).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1142).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1142).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1142)])
  omega
private theorem exists_1143 : ∃ p : ℕ, p.Prime ∧ 1143 < p ∧ p ≤ 1143 + (1143).sqrt + 3 + 3 * (2 * (1143).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1143).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1143).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1143)])
  omega
private theorem exists_1144 : ∃ p : ℕ, p.Prime ∧ 1144 < p ∧ p ≤ 1144 + (1144).sqrt + 3 + 3 * (2 * (1144).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1144).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1144).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1144)])
  omega
private theorem exists_1145 : ∃ p : ℕ, p.Prime ∧ 1145 < p ∧ p ≤ 1145 + (1145).sqrt + 3 + 3 * (2 * (1145).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1145).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1145).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1145)])
  omega
private theorem exists_1146 : ∃ p : ℕ, p.Prime ∧ 1146 < p ∧ p ≤ 1146 + (1146).sqrt + 3 + 3 * (2 * (1146).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1146).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1146).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1146)])
  omega
private theorem exists_1147 : ∃ p : ℕ, p.Prime ∧ 1147 < p ∧ p ≤ 1147 + (1147).sqrt + 3 + 3 * (2 * (1147).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1147).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1147).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1147)])
  omega
private theorem exists_1148 : ∃ p : ℕ, p.Prime ∧ 1148 < p ∧ p ≤ 1148 + (1148).sqrt + 3 + 3 * (2 * (1148).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1148).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1148).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1148)])
  omega
private theorem exists_1149 : ∃ p : ℕ, p.Prime ∧ 1149 < p ∧ p ≤ 1149 + (1149).sqrt + 3 + 3 * (2 * (1149).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1149).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1149).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1149)])
  omega
private theorem exists_1150 : ∃ p : ℕ, p.Prime ∧ 1150 < p ∧ p ≤ 1150 + (1150).sqrt + 3 + 3 * (2 * (1150).sqrt + 3).sqrt := by
  refine ⟨1151, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1150).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1150).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1150)])
  omega
private theorem exists_1151 : ∃ p : ℕ, p.Prime ∧ 1151 < p ∧ p ≤ 1151 + (1151).sqrt + 3 + 3 * (2 * (1151).sqrt + 3).sqrt := by
  refine ⟨1153, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1151).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1151).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1151)])
  omega
private theorem exists_1152 : ∃ p : ℕ, p.Prime ∧ 1152 < p ∧ p ≤ 1152 + (1152).sqrt + 3 + 3 * (2 * (1152).sqrt + 3).sqrt := by
  refine ⟨1153, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1152).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1152).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1152)])
  omega
private theorem exists_1153 : ∃ p : ℕ, p.Prime ∧ 1153 < p ∧ p ≤ 1153 + (1153).sqrt + 3 + 3 * (2 * (1153).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1153).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1153).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1153)])
  omega
private theorem exists_1154 : ∃ p : ℕ, p.Prime ∧ 1154 < p ∧ p ≤ 1154 + (1154).sqrt + 3 + 3 * (2 * (1154).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1154).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1154).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1154)])
  omega
private theorem exists_1155 : ∃ p : ℕ, p.Prime ∧ 1155 < p ∧ p ≤ 1155 + (1155).sqrt + 3 + 3 * (2 * (1155).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 33 ≤ (1155).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1155).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1155)])
  omega
private theorem exists_1156 : ∃ p : ℕ, p.Prime ∧ 1156 < p ∧ p ≤ 1156 + (1156).sqrt + 3 + 3 * (2 * (1156).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1156).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1156).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1156)])
  omega
private theorem exists_1157 : ∃ p : ℕ, p.Prime ∧ 1157 < p ∧ p ≤ 1157 + (1157).sqrt + 3 + 3 * (2 * (1157).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1157).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1157).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1157)])
  omega
private theorem exists_1158 : ∃ p : ℕ, p.Prime ∧ 1158 < p ∧ p ≤ 1158 + (1158).sqrt + 3 + 3 * (2 * (1158).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1158).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1158).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1158)])
  omega
private theorem exists_1159 : ∃ p : ℕ, p.Prime ∧ 1159 < p ∧ p ≤ 1159 + (1159).sqrt + 3 + 3 * (2 * (1159).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1159).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1159).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1159)])
  omega
private theorem exists_1160 : ∃ p : ℕ, p.Prime ∧ 1160 < p ∧ p ≤ 1160 + (1160).sqrt + 3 + 3 * (2 * (1160).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1160).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1160).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1160)])
  omega
private theorem exists_1161 : ∃ p : ℕ, p.Prime ∧ 1161 < p ∧ p ≤ 1161 + (1161).sqrt + 3 + 3 * (2 * (1161).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1161).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1161).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1161)])
  omega
private theorem exists_1162 : ∃ p : ℕ, p.Prime ∧ 1162 < p ∧ p ≤ 1162 + (1162).sqrt + 3 + 3 * (2 * (1162).sqrt + 3).sqrt := by
  refine ⟨1163, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1162).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1162).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1162)])
  omega
private theorem exists_1163 : ∃ p : ℕ, p.Prime ∧ 1163 < p ∧ p ≤ 1163 + (1163).sqrt + 3 + 3 * (2 * (1163).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1163).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1163).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1163)])
  omega
private theorem exists_1164 : ∃ p : ℕ, p.Prime ∧ 1164 < p ∧ p ≤ 1164 + (1164).sqrt + 3 + 3 * (2 * (1164).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1164).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1164).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1164)])
  omega
private theorem exists_1165 : ∃ p : ℕ, p.Prime ∧ 1165 < p ∧ p ≤ 1165 + (1165).sqrt + 3 + 3 * (2 * (1165).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1165).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1165).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1165)])
  omega
private theorem exists_1166 : ∃ p : ℕ, p.Prime ∧ 1166 < p ∧ p ≤ 1166 + (1166).sqrt + 3 + 3 * (2 * (1166).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1166).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1166).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1166)])
  omega
private theorem exists_1167 : ∃ p : ℕ, p.Prime ∧ 1167 < p ∧ p ≤ 1167 + (1167).sqrt + 3 + 3 * (2 * (1167).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1167).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1167).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1167)])
  omega
private theorem exists_1168 : ∃ p : ℕ, p.Prime ∧ 1168 < p ∧ p ≤ 1168 + (1168).sqrt + 3 + 3 * (2 * (1168).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1168).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1168).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1168)])
  omega
private theorem exists_1169 : ∃ p : ℕ, p.Prime ∧ 1169 < p ∧ p ≤ 1169 + (1169).sqrt + 3 + 3 * (2 * (1169).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1169).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1169).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1169)])
  omega
private theorem exists_1170 : ∃ p : ℕ, p.Prime ∧ 1170 < p ∧ p ≤ 1170 + (1170).sqrt + 3 + 3 * (2 * (1170).sqrt + 3).sqrt := by
  refine ⟨1171, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1170).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1170).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1170)])
  omega
private theorem exists_1171 : ∃ p : ℕ, p.Prime ∧ 1171 < p ∧ p ≤ 1171 + (1171).sqrt + 3 + 3 * (2 * (1171).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1171).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1171).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1171)])
  omega
private theorem exists_1172 : ∃ p : ℕ, p.Prime ∧ 1172 < p ∧ p ≤ 1172 + (1172).sqrt + 3 + 3 * (2 * (1172).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1172).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1172).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1172)])
  omega
private theorem exists_1173 : ∃ p : ℕ, p.Prime ∧ 1173 < p ∧ p ≤ 1173 + (1173).sqrt + 3 + 3 * (2 * (1173).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1173).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1173).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1173)])
  omega
private theorem exists_1174 : ∃ p : ℕ, p.Prime ∧ 1174 < p ∧ p ≤ 1174 + (1174).sqrt + 3 + 3 * (2 * (1174).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1174).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1174).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1174)])
  omega
private theorem exists_1175 : ∃ p : ℕ, p.Prime ∧ 1175 < p ∧ p ≤ 1175 + (1175).sqrt + 3 + 3 * (2 * (1175).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1175).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1175).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1175)])
  omega
private theorem exists_1176 : ∃ p : ℕ, p.Prime ∧ 1176 < p ∧ p ≤ 1176 + (1176).sqrt + 3 + 3 * (2 * (1176).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1176).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1176).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1176)])
  omega
private theorem exists_1177 : ∃ p : ℕ, p.Prime ∧ 1177 < p ∧ p ≤ 1177 + (1177).sqrt + 3 + 3 * (2 * (1177).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1177).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1177).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1177)])
  omega
private theorem exists_1178 : ∃ p : ℕ, p.Prime ∧ 1178 < p ∧ p ≤ 1178 + (1178).sqrt + 3 + 3 * (2 * (1178).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1178).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1178).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1178)])
  omega
private theorem exists_1179 : ∃ p : ℕ, p.Prime ∧ 1179 < p ∧ p ≤ 1179 + (1179).sqrt + 3 + 3 * (2 * (1179).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1179).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1179).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1179)])
  omega
private theorem exists_1180 : ∃ p : ℕ, p.Prime ∧ 1180 < p ∧ p ≤ 1180 + (1180).sqrt + 3 + 3 * (2 * (1180).sqrt + 3).sqrt := by
  refine ⟨1181, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1180).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1180).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1180)])
  omega
private theorem exists_1181 : ∃ p : ℕ, p.Prime ∧ 1181 < p ∧ p ≤ 1181 + (1181).sqrt + 3 + 3 * (2 * (1181).sqrt + 3).sqrt := by
  refine ⟨1187, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1181).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1181).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1181)])
  omega
private theorem exists_1182 : ∃ p : ℕ, p.Prime ∧ 1182 < p ∧ p ≤ 1182 + (1182).sqrt + 3 + 3 * (2 * (1182).sqrt + 3).sqrt := by
  refine ⟨1187, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1182).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1182).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1182)])
  omega
private theorem exists_1183 : ∃ p : ℕ, p.Prime ∧ 1183 < p ∧ p ≤ 1183 + (1183).sqrt + 3 + 3 * (2 * (1183).sqrt + 3).sqrt := by
  refine ⟨1187, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1183).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1183).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1183)])
  omega
private theorem exists_1184 : ∃ p : ℕ, p.Prime ∧ 1184 < p ∧ p ≤ 1184 + (1184).sqrt + 3 + 3 * (2 * (1184).sqrt + 3).sqrt := by
  refine ⟨1187, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1184).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1184).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1184)])
  omega
private theorem exists_1185 : ∃ p : ℕ, p.Prime ∧ 1185 < p ∧ p ≤ 1185 + (1185).sqrt + 3 + 3 * (2 * (1185).sqrt + 3).sqrt := by
  refine ⟨1187, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1185).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1185).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1185)])
  omega
private theorem exists_1186 : ∃ p : ℕ, p.Prime ∧ 1186 < p ∧ p ≤ 1186 + (1186).sqrt + 3 + 3 * (2 * (1186).sqrt + 3).sqrt := by
  refine ⟨1187, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1186).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1186).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1186)])
  omega
private theorem exists_1187 : ∃ p : ℕ, p.Prime ∧ 1187 < p ∧ p ≤ 1187 + (1187).sqrt + 3 + 3 * (2 * (1187).sqrt + 3).sqrt := by
  refine ⟨1193, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1187).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1187).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1187)])
  omega
private theorem exists_1188 : ∃ p : ℕ, p.Prime ∧ 1188 < p ∧ p ≤ 1188 + (1188).sqrt + 3 + 3 * (2 * (1188).sqrt + 3).sqrt := by
  refine ⟨1193, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1188).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1188).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1188)])
  omega
private theorem exists_1189 : ∃ p : ℕ, p.Prime ∧ 1189 < p ∧ p ≤ 1189 + (1189).sqrt + 3 + 3 * (2 * (1189).sqrt + 3).sqrt := by
  refine ⟨1193, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1189).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1189).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1189)])
  omega
private theorem exists_1190 : ∃ p : ℕ, p.Prime ∧ 1190 < p ∧ p ≤ 1190 + (1190).sqrt + 3 + 3 * (2 * (1190).sqrt + 3).sqrt := by
  refine ⟨1193, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1190).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1190).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1190)])
  omega
private theorem exists_1191 : ∃ p : ℕ, p.Prime ∧ 1191 < p ∧ p ≤ 1191 + (1191).sqrt + 3 + 3 * (2 * (1191).sqrt + 3).sqrt := by
  refine ⟨1193, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1191).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1191).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1191)])
  omega
private theorem exists_1192 : ∃ p : ℕ, p.Prime ∧ 1192 < p ∧ p ≤ 1192 + (1192).sqrt + 3 + 3 * (2 * (1192).sqrt + 3).sqrt := by
  refine ⟨1193, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1192).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1192).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1192)])
  omega
private theorem exists_1193 : ∃ p : ℕ, p.Prime ∧ 1193 < p ∧ p ≤ 1193 + (1193).sqrt + 3 + 3 * (2 * (1193).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1193).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1193).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1193)])
  omega
private theorem exists_1194 : ∃ p : ℕ, p.Prime ∧ 1194 < p ∧ p ≤ 1194 + (1194).sqrt + 3 + 3 * (2 * (1194).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1194).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1194).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1194)])
  omega
private theorem exists_1195 : ∃ p : ℕ, p.Prime ∧ 1195 < p ∧ p ≤ 1195 + (1195).sqrt + 3 + 3 * (2 * (1195).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1195).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1195).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1195)])
  omega
private theorem exists_1196 : ∃ p : ℕ, p.Prime ∧ 1196 < p ∧ p ≤ 1196 + (1196).sqrt + 3 + 3 * (2 * (1196).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1196).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1196).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1196)])
  omega
private theorem exists_1197 : ∃ p : ℕ, p.Prime ∧ 1197 < p ∧ p ≤ 1197 + (1197).sqrt + 3 + 3 * (2 * (1197).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1197).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1197).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1197)])
  omega
private theorem exists_1198 : ∃ p : ℕ, p.Prime ∧ 1198 < p ∧ p ≤ 1198 + (1198).sqrt + 3 + 3 * (2 * (1198).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1198).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1198).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1198)])
  omega
private theorem exists_1199 : ∃ p : ℕ, p.Prime ∧ 1199 < p ∧ p ≤ 1199 + (1199).sqrt + 3 + 3 * (2 * (1199).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1199).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1199).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1199)])
  omega
private theorem exists_1200 : ∃ p : ℕ, p.Prime ∧ 1200 < p ∧ p ≤ 1200 + (1200).sqrt + 3 + 3 * (2 * (1200).sqrt + 3).sqrt := by
  refine ⟨1201, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1200).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1200).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1200)])
  omega
private theorem exists_1201 : ∃ p : ℕ, p.Prime ∧ 1201 < p ∧ p ≤ 1201 + (1201).sqrt + 3 + 3 * (2 * (1201).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1201).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1201).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1201)])
  omega
private theorem exists_1202 : ∃ p : ℕ, p.Prime ∧ 1202 < p ∧ p ≤ 1202 + (1202).sqrt + 3 + 3 * (2 * (1202).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1202).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1202).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1202)])
  omega
private theorem exists_1203 : ∃ p : ℕ, p.Prime ∧ 1203 < p ∧ p ≤ 1203 + (1203).sqrt + 3 + 3 * (2 * (1203).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1203).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1203).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1203)])
  omega
private theorem exists_1204 : ∃ p : ℕ, p.Prime ∧ 1204 < p ∧ p ≤ 1204 + (1204).sqrt + 3 + 3 * (2 * (1204).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1204).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1204).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1204)])
  omega
private theorem exists_1205 : ∃ p : ℕ, p.Prime ∧ 1205 < p ∧ p ≤ 1205 + (1205).sqrt + 3 + 3 * (2 * (1205).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1205).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1205).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1205)])
  omega
private theorem exists_1206 : ∃ p : ℕ, p.Prime ∧ 1206 < p ∧ p ≤ 1206 + (1206).sqrt + 3 + 3 * (2 * (1206).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1206).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1206).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1206)])
  omega
private theorem exists_1207 : ∃ p : ℕ, p.Prime ∧ 1207 < p ∧ p ≤ 1207 + (1207).sqrt + 3 + 3 * (2 * (1207).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1207).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1207).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1207)])
  omega
private theorem exists_1208 : ∃ p : ℕ, p.Prime ∧ 1208 < p ∧ p ≤ 1208 + (1208).sqrt + 3 + 3 * (2 * (1208).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1208).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1208).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1208)])
  omega
private theorem exists_1209 : ∃ p : ℕ, p.Prime ∧ 1209 < p ∧ p ≤ 1209 + (1209).sqrt + 3 + 3 * (2 * (1209).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1209).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1209).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1209)])
  omega
private theorem exists_1210 : ∃ p : ℕ, p.Prime ∧ 1210 < p ∧ p ≤ 1210 + (1210).sqrt + 3 + 3 * (2 * (1210).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1210).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1210).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1210)])
  omega
private theorem exists_1211 : ∃ p : ℕ, p.Prime ∧ 1211 < p ∧ p ≤ 1211 + (1211).sqrt + 3 + 3 * (2 * (1211).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1211).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1211).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1211)])
  omega
private theorem exists_1212 : ∃ p : ℕ, p.Prime ∧ 1212 < p ∧ p ≤ 1212 + (1212).sqrt + 3 + 3 * (2 * (1212).sqrt + 3).sqrt := by
  refine ⟨1213, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1212).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1212).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1212)])
  omega
private theorem exists_1213 : ∃ p : ℕ, p.Prime ∧ 1213 < p ∧ p ≤ 1213 + (1213).sqrt + 3 + 3 * (2 * (1213).sqrt + 3).sqrt := by
  refine ⟨1217, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1213).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1213).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1213)])
  omega
private theorem exists_1214 : ∃ p : ℕ, p.Prime ∧ 1214 < p ∧ p ≤ 1214 + (1214).sqrt + 3 + 3 * (2 * (1214).sqrt + 3).sqrt := by
  refine ⟨1217, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1214).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1214).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1214)])
  omega
private theorem exists_1215 : ∃ p : ℕ, p.Prime ∧ 1215 < p ∧ p ≤ 1215 + (1215).sqrt + 3 + 3 * (2 * (1215).sqrt + 3).sqrt := by
  refine ⟨1217, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1215).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1215).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1215)])
  omega
private theorem exists_1216 : ∃ p : ℕ, p.Prime ∧ 1216 < p ∧ p ≤ 1216 + (1216).sqrt + 3 + 3 * (2 * (1216).sqrt + 3).sqrt := by
  refine ⟨1217, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1216).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1216).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1216)])
  omega
private theorem exists_1217 : ∃ p : ℕ, p.Prime ∧ 1217 < p ∧ p ≤ 1217 + (1217).sqrt + 3 + 3 * (2 * (1217).sqrt + 3).sqrt := by
  refine ⟨1223, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1217).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1217).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1217)])
  omega
private theorem exists_1218 : ∃ p : ℕ, p.Prime ∧ 1218 < p ∧ p ≤ 1218 + (1218).sqrt + 3 + 3 * (2 * (1218).sqrt + 3).sqrt := by
  refine ⟨1223, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1218).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1218).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1218)])
  omega
private theorem exists_1219 : ∃ p : ℕ, p.Prime ∧ 1219 < p ∧ p ≤ 1219 + (1219).sqrt + 3 + 3 * (2 * (1219).sqrt + 3).sqrt := by
  refine ⟨1223, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1219).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1219).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1219)])
  omega
private theorem exists_1220 : ∃ p : ℕ, p.Prime ∧ 1220 < p ∧ p ≤ 1220 + (1220).sqrt + 3 + 3 * (2 * (1220).sqrt + 3).sqrt := by
  refine ⟨1223, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1220).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1220).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1220)])
  omega
private theorem exists_1221 : ∃ p : ℕ, p.Prime ∧ 1221 < p ∧ p ≤ 1221 + (1221).sqrt + 3 + 3 * (2 * (1221).sqrt + 3).sqrt := by
  refine ⟨1223, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1221).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1221).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1221)])
  omega
private theorem exists_1222 : ∃ p : ℕ, p.Prime ∧ 1222 < p ∧ p ≤ 1222 + (1222).sqrt + 3 + 3 * (2 * (1222).sqrt + 3).sqrt := by
  refine ⟨1223, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1222).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1222).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1222)])
  omega
private theorem exists_1223 : ∃ p : ℕ, p.Prime ∧ 1223 < p ∧ p ≤ 1223 + (1223).sqrt + 3 + 3 * (2 * (1223).sqrt + 3).sqrt := by
  refine ⟨1229, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1223).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1223).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1223)])
  omega
private theorem exists_1224 : ∃ p : ℕ, p.Prime ∧ 1224 < p ∧ p ≤ 1224 + (1224).sqrt + 3 + 3 * (2 * (1224).sqrt + 3).sqrt := by
  refine ⟨1229, by norm_num, by norm_num, ?_⟩
  have hs1 : 34 ≤ (1224).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1224).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1224)])
  omega
private theorem exists_1225 : ∃ p : ℕ, p.Prime ∧ 1225 < p ∧ p ≤ 1225 + (1225).sqrt + 3 + 3 * (2 * (1225).sqrt + 3).sqrt := by
  refine ⟨1229, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1225).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1225).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1225)])
  omega
private theorem exists_1226 : ∃ p : ℕ, p.Prime ∧ 1226 < p ∧ p ≤ 1226 + (1226).sqrt + 3 + 3 * (2 * (1226).sqrt + 3).sqrt := by
  refine ⟨1229, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1226).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1226).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1226)])
  omega
private theorem exists_1227 : ∃ p : ℕ, p.Prime ∧ 1227 < p ∧ p ≤ 1227 + (1227).sqrt + 3 + 3 * (2 * (1227).sqrt + 3).sqrt := by
  refine ⟨1229, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1227).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1227).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1227)])
  omega
private theorem exists_1228 : ∃ p : ℕ, p.Prime ∧ 1228 < p ∧ p ≤ 1228 + (1228).sqrt + 3 + 3 * (2 * (1228).sqrt + 3).sqrt := by
  refine ⟨1229, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1228).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1228).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1228)])
  omega
private theorem exists_1229 : ∃ p : ℕ, p.Prime ∧ 1229 < p ∧ p ≤ 1229 + (1229).sqrt + 3 + 3 * (2 * (1229).sqrt + 3).sqrt := by
  refine ⟨1231, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1229).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1229).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1229)])
  omega
private theorem exists_1230 : ∃ p : ℕ, p.Prime ∧ 1230 < p ∧ p ≤ 1230 + (1230).sqrt + 3 + 3 * (2 * (1230).sqrt + 3).sqrt := by
  refine ⟨1231, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1230).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1230).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1230)])
  omega
private theorem exists_1231 : ∃ p : ℕ, p.Prime ∧ 1231 < p ∧ p ≤ 1231 + (1231).sqrt + 3 + 3 * (2 * (1231).sqrt + 3).sqrt := by
  refine ⟨1237, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1231).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1231).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1231)])
  omega
private theorem exists_1232 : ∃ p : ℕ, p.Prime ∧ 1232 < p ∧ p ≤ 1232 + (1232).sqrt + 3 + 3 * (2 * (1232).sqrt + 3).sqrt := by
  refine ⟨1237, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1232).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1232).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1232)])
  omega
private theorem exists_1233 : ∃ p : ℕ, p.Prime ∧ 1233 < p ∧ p ≤ 1233 + (1233).sqrt + 3 + 3 * (2 * (1233).sqrt + 3).sqrt := by
  refine ⟨1237, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1233).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1233).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1233)])
  omega
private theorem exists_1234 : ∃ p : ℕ, p.Prime ∧ 1234 < p ∧ p ≤ 1234 + (1234).sqrt + 3 + 3 * (2 * (1234).sqrt + 3).sqrt := by
  refine ⟨1237, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1234).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1234).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1234)])
  omega
private theorem exists_1235 : ∃ p : ℕ, p.Prime ∧ 1235 < p ∧ p ≤ 1235 + (1235).sqrt + 3 + 3 * (2 * (1235).sqrt + 3).sqrt := by
  refine ⟨1237, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1235).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1235).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1235)])
  omega
private theorem exists_1236 : ∃ p : ℕ, p.Prime ∧ 1236 < p ∧ p ≤ 1236 + (1236).sqrt + 3 + 3 * (2 * (1236).sqrt + 3).sqrt := by
  refine ⟨1237, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1236).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1236).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1236)])
  omega
private theorem exists_1237 : ∃ p : ℕ, p.Prime ∧ 1237 < p ∧ p ≤ 1237 + (1237).sqrt + 3 + 3 * (2 * (1237).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1237).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1237).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1237)])
  omega
private theorem exists_1238 : ∃ p : ℕ, p.Prime ∧ 1238 < p ∧ p ≤ 1238 + (1238).sqrt + 3 + 3 * (2 * (1238).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1238).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1238).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1238)])
  omega
private theorem exists_1239 : ∃ p : ℕ, p.Prime ∧ 1239 < p ∧ p ≤ 1239 + (1239).sqrt + 3 + 3 * (2 * (1239).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1239).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1239).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1239)])
  omega
private theorem exists_1240 : ∃ p : ℕ, p.Prime ∧ 1240 < p ∧ p ≤ 1240 + (1240).sqrt + 3 + 3 * (2 * (1240).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1240).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1240).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1240)])
  omega
private theorem exists_1241 : ∃ p : ℕ, p.Prime ∧ 1241 < p ∧ p ≤ 1241 + (1241).sqrt + 3 + 3 * (2 * (1241).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1241).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1241).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1241)])
  omega
private theorem exists_1242 : ∃ p : ℕ, p.Prime ∧ 1242 < p ∧ p ≤ 1242 + (1242).sqrt + 3 + 3 * (2 * (1242).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1242).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1242).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1242)])
  omega
private theorem exists_1243 : ∃ p : ℕ, p.Prime ∧ 1243 < p ∧ p ≤ 1243 + (1243).sqrt + 3 + 3 * (2 * (1243).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1243).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1243).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1243)])
  omega
private theorem exists_1244 : ∃ p : ℕ, p.Prime ∧ 1244 < p ∧ p ≤ 1244 + (1244).sqrt + 3 + 3 * (2 * (1244).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1244).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1244).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1244)])
  omega
private theorem exists_1245 : ∃ p : ℕ, p.Prime ∧ 1245 < p ∧ p ≤ 1245 + (1245).sqrt + 3 + 3 * (2 * (1245).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1245).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1245).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1245)])
  omega
private theorem exists_1246 : ∃ p : ℕ, p.Prime ∧ 1246 < p ∧ p ≤ 1246 + (1246).sqrt + 3 + 3 * (2 * (1246).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1246).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1246).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1246)])
  omega
private theorem exists_1247 : ∃ p : ℕ, p.Prime ∧ 1247 < p ∧ p ≤ 1247 + (1247).sqrt + 3 + 3 * (2 * (1247).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1247).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1247).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1247)])
  omega
private theorem exists_1248 : ∃ p : ℕ, p.Prime ∧ 1248 < p ∧ p ≤ 1248 + (1248).sqrt + 3 + 3 * (2 * (1248).sqrt + 3).sqrt := by
  refine ⟨1249, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1248).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1248).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1248)])
  omega
private theorem exists_1249 : ∃ p : ℕ, p.Prime ∧ 1249 < p ∧ p ≤ 1249 + (1249).sqrt + 3 + 3 * (2 * (1249).sqrt + 3).sqrt := by
  refine ⟨1259, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1249).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1249).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1249)])
  omega
private theorem exists_1250 : ∃ p : ℕ, p.Prime ∧ 1250 < p ∧ p ≤ 1250 + (1250).sqrt + 3 + 3 * (2 * (1250).sqrt + 3).sqrt := by
  refine ⟨1259, by norm_num, by norm_num, ?_⟩
  have hs1 : 35 ≤ (1250).sqrt := Nat.le_sqrt.mpr (by norm_num)
  have hs2 : 8 ≤ (2 * (1250).sqrt + 3).sqrt := Nat.le_sqrt.mpr (by nlinarith [Nat.sqrt_le (1250)])
  omega

private theorem block_1101_1125 (x : ℕ) (hlo : 1101 ≤ x) (hhi : x ≤ 1125) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1126_1150 (x : ℕ) (hlo : 1126 ≤ x) (hhi : x ≤ 1150) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1151_1175 (x : ℕ) (hlo : 1151 ≤ x) (hhi : x ≤ 1175) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1176_1200 (x : ℕ) (hlo : 1176 ≤ x) (hhi : x ≤ 1200) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
private theorem block_1201_1225 (x : ℕ) (hlo : 1201 ≤ x) (hhi : x ≤ 1225) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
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
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
private theorem block_1226_1250 (x : ℕ) (hlo : 1226 ≤ x) (hhi : x ≤ 1250) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  interval_cases x
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250

private theorem of_range (x : ℕ) (hlo : 1101 ≤ x) (hN : x ≤ 1250) :
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt := by
  rcases Nat.lt_or_ge x 1126 with h1126 | h1126
  · exact block_1101_1125 x hlo (Nat.lt_succ_iff.mp h1126)
  rcases Nat.lt_or_ge x 1151 with h1151 | h1151
  · exact block_1126_1150 x h1126 (Nat.lt_succ_iff.mp h1151)
  rcases Nat.lt_or_ge x 1176 with h1176 | h1176
  · exact block_1151_1175 x h1151 (Nat.lt_succ_iff.mp h1176)
  rcases Nat.lt_or_ge x 1201 with h1201 | h1201
  · exact block_1176_1200 x h1176 (Nat.lt_succ_iff.mp h1201)
  rcases Nat.lt_or_ge x 1226 with h1226 | h1226
  · exact block_1201_1225 x h1201 (Nat.lt_succ_iff.mp h1226)
  exact block_1226_1250 x h1226 hN

def H1 : Prop := ∀ x : ℕ, 1100 < x → x ≤ 1250 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

def H2 : Prop := ∀ x : ℕ, 1250 < x → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + (x).sqrt + 3 + 3 * (2 * (x).sqrt + 3).sqrt

theorem H1_holds : H1 := by
  intro x hlo hhi
  have hl : 1101 ≤ x := by omega
  exact of_range x hl hhi

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 1250
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

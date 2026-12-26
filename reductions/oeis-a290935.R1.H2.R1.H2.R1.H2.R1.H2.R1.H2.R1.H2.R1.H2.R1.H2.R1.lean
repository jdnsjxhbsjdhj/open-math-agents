import OMAReductions.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a290935.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1320 (cases in [1171, 1320]). -/

namespace OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1171 : ∃ x y z w : ℕ, 2 * 1171 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 42, 7, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ x y z w : ℕ, 2 * 1172 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 5, 36, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ x y z w : ℕ, 2 * 1173 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 47, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ x y z w : ℕ, 2 * 1174 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 3, 20, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ x y z w : ℕ, 2 * 1175 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 27, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ x y z w : ℕ, 2 * 1176 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 10, 32, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ x y z w : ℕ, 2 * 1177 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 41, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ x y z w : ℕ, 2 * 1178 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 47, 12, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ x y z w : ℕ, 2 * 1179 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 45, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ x y z w : ℕ, 2 * 1180 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 44, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ x y z w : ℕ, 2 * 1181 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 35, 33, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ x y z w : ℕ, 2 * 1182 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 21, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ x y z w : ℕ, 2 * 1183 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 37, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ x y z w : ℕ, 2 * 1184 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 48, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ x y z w : ℕ, 2 * 1185 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 17, 41, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ x y z w : ℕ, 2 * 1186 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 36, 26, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ x y z w : ℕ, 2 * 1187 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 25, 39, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ x y z w : ℕ, 2 * 1188 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 1, 46, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ x y z w : ℕ, 2 * 1189 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 37, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ x y z w : ℕ, 2 * 1190 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 34, 0, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ x y z w : ℕ, 2 * 1191 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 2, 47, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ x y z w : ℕ, 2 * 1192 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 21, 28, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ x y z w : ℕ, 2 * 1193 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 29, 39, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ x y z w : ℕ, 2 * 1194 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 6, 48, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ x y z w : ℕ, 2 * 1195 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 7, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ x y z w : ℕ, 2 * 1196 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 5, 48, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ x y z w : ℕ, 2 * 1197 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 15, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ x y z w : ℕ, 2 * 1198 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 21, 44, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ x y z w : ℕ, 2 * 1199 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 45, 18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ x y z w : ℕ, 2 * 1200 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 33, 36, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ x y z w : ℕ, 2 * 1201 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 12, 7, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ x y z w : ℕ, 2 * 1202 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 38, 0, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ x y z w : ℕ, 2 * 1203 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 2, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ x y z w : ℕ, 2 * 1204 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 22, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ x y z w : ℕ, 2 * 1205 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 11, 9, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ x y z w : ℕ, 2 * 1206 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 12, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ x y z w : ℕ, 2 * 1207 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 33, 29, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ x y z w : ℕ, 2 * 1208 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 44, 9, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ x y z w : ℕ, 2 * 1209 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 27, 3, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ x y z w : ℕ, 2 * 1210 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 22, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ x y z w : ℕ, 2 * 1211 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 13, 39, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ x y z w : ℕ, 2 * 1212 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 39, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ x y z w : ℕ, 2 * 1213 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨4, 9, 37, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ x y z w : ℕ, 2 * 1214 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 48, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ x y z w : ℕ, 2 * 1215 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 39, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ x y z w : ℕ, 2 * 1216 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 27, 32, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ x y z w : ℕ, 2 * 1217 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 19, 45, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ x y z w : ℕ, 2 * 1218 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 7, 28, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ x y z w : ℕ, 2 * 1219 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 27, 35, 22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ x y z w : ℕ, 2 * 1220 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 11, 36, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ x y z w : ℕ, 2 * 1221 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 5, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ x y z w : ℕ, 2 * 1222 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 36, 32, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ x y z w : ℕ, 2 * 1223 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 15, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ x y z w : ℕ, 2 * 1224 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 42, 3, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ x y z w : ℕ, 2 * 1225 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 15, 44, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ x y z w : ℕ, 2 * 1226 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 10, 48, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ x y z w : ℕ, 2 * 1227 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 38, 29, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ x y z w : ℕ, 2 * 1228 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 36, 31, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ x y z w : ℕ, 2 * 1229 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 23, 33, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ x y z w : ℕ, 2 * 1230 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 18, 36, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ x y z w : ℕ, 2 * 1231 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 17, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ x y z w : ℕ, 2 * 1232 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 16, 0, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ x y z w : ℕ, 2 * 1233 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 16, 43, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ x y z w : ℕ, 2 * 1234 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 38, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ x y z w : ℕ, 2 * 1235 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 25, 9, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ x y z w : ℕ, 2 * 1236 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 2, 44, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ x y z w : ℕ, 2 * 1237 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 25, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ x y z w : ℕ, 2 * 1238 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 29, 6, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ x y z w : ℕ, 2 * 1239 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 23, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ x y z w : ℕ, 2 * 1240 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 6, 40, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ x y z w : ℕ, 2 * 1241 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 35, 33, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ x y z w : ℕ, 2 * 1242 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 18, 15, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ x y z w : ℕ, 2 * 1243 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 43, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ x y z w : ℕ, 2 * 1244 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 23, 42, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ x y z w : ℕ, 2 * 1245 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 23, 19, 40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ x y z w : ℕ, 2 * 1246 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 42, 7, 26, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ x y z w : ℕ, 2 * 1247 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 35, 30, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ x y z w : ℕ, 2 * 1248 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 18, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ x y z w : ℕ, 2 * 1249 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 27, 37, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ x y z w : ℕ, 2 * 1250 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 14, 39, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ x y z w : ℕ, 2 * 1251 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 19, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ x y z w : ℕ, 2 * 1252 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 26, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ x y z w : ℕ, 2 * 1253 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 16, 15, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ x y z w : ℕ, 2 * 1254 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 3, 48, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ x y z w : ℕ, 2 * 1255 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 38, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ x y z w : ℕ, 2 * 1256 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 13, 24, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ x y z w : ℕ, 2 * 1257 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 15, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ x y z w : ℕ, 2 * 1258 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 4, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ x y z w : ℕ, 2 * 1259 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 27, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ x y z w : ℕ, 2 * 1260 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 12, 21, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ x y z w : ℕ, 2 * 1261 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 29, 41, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ x y z w : ℕ, 2 * 1262 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 46, 18, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ x y z w : ℕ, 2 * 1263 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 1, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ x y z w : ℕ, 2 * 1264 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 4, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ x y z w : ℕ, 2 * 1265 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 13, 39, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ x y z w : ℕ, 2 * 1266 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 14, 20, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ x y z w : ℕ, 2 * 1267 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 33, 34, 17, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ x y z w : ℕ, 2 * 1268 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 6, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ x y z w : ℕ, 2 * 1269 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 33, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ x y z w : ℕ, 2 * 1270 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 46, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ x y z w : ℕ, 2 * 1271 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 7, 27, 42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ x y z w : ℕ, 2 * 1272 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 15, 36, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ x y z w : ℕ, 2 * 1273 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 39, 20, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ x y z w : ℕ, 2 * 1274 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 31, 12, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ x y z w : ℕ, 2 * 1275 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 7, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ x y z w : ℕ, 2 * 1276 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 18, 38, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ x y z w : ℕ, 2 * 1277 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 1, 45, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ x y z w : ℕ, 2 * 1278 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 13, 40, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ x y z w : ℕ, 2 * 1279 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 21, 1, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ x y z w : ℕ, 2 * 1280 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 2, 21, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ x y z w : ℕ, 2 * 1281 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 40, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ x y z w : ℕ, 2 * 1282 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 42, 4, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ x y z w : ℕ, 2 * 1283 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 23, 45, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ x y z w : ℕ, 2 * 1284 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 3, 48, 16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ x y z w : ℕ, 2 * 1285 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 44, 25, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ x y z w : ℕ, 2 * 1286 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 10, 48, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ x y z w : ℕ, 2 * 1287 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 5, 50, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ x y z w : ℕ, 2 * 1288 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 21, 44, 14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ x y z w : ℕ, 2 * 1289 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 5, 45, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ x y z w : ℕ, 2 * 1290 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 12, 6, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ x y z w : ℕ, 2 * 1291 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 9, 1, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ x y z w : ℕ, 2 * 1292 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 35, 24, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ x y z w : ℕ, 2 * 1293 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 11, 8, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ x y z w : ℕ, 2 * 1294 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 12, 40, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ x y z w : ℕ, 2 * 1295 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨3, 17, 42, 23, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ x y z w : ℕ, 2 * 1296 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 30, 18, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ x y z w : ℕ, 2 * 1297 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 45, 13, 20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ x y z w : ℕ, 2 * 1298 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 16, 48, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ x y z w : ℕ, 2 * 1299 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 14, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ x y z w : ℕ, 2 * 1300 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 34, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ x y z w : ℕ, 2 * 1301 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 1, 51, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ x y z w : ℕ, 2 * 1302 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 38, 34, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ x y z w : ℕ, 2 * 1303 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 6, 47, 19, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ x y z w : ℕ, 2 * 1304 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 29, 18, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ x y z w : ℕ, 2 * 1305 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 0, 3, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ x y z w : ℕ, 2 * 1306 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 24, 44, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ x y z w : ℕ, 2 * 1307 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 25, 30, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ x y z w : ℕ, 2 * 1308 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 6, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ x y z w : ℕ, 2 * 1309 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 20, 47, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ x y z w : ℕ, 2 * 1310 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 8, 21, 46, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ x y z w : ℕ, 2 * 1311 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 10, 41, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ x y z w : ℕ, 2 * 1312 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 30, 40, 11, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ x y z w : ℕ, 2 * 1313 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 4, 33, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ x y z w : ℕ, 2 * 1314 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 9, 42, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ x y z w : ℕ, 2 * 1315 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 3, 11, 50, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ x y z w : ℕ, 2 * 1316 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 10, 48, 15, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ x y z w : ℕ, 2 * 1317 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 3, 15, 49, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ x y z w : ℕ, 2 * 1318 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨2, 24, 11, 44, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ x y z w : ℕ, 2 * 1319 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨1, 35, 18, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ x y z w : ℕ, 2 * 1320 + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime :=
  ⟨0, 36, 36, 7, by norm_num, by norm_num, by norm_num⟩

private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
private theorem block_1196_1220 (n : ℕ) (hlo : 1196 ≤ n) (hhi : n ≤ 1220) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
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
private theorem block_1221_1245 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1245) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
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
private theorem block_1246_1270 (n : ℕ) (hlo : 1246 ≤ n) (hhi : n ≤ 1270) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
private theorem block_1271_1295 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1295) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
private theorem block_1296_1320 (n : ℕ) (hlo : 1296 ≤ n) (hhi : n ≤ 1320) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  interval_cases n
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320

private theorem of_range (n : ℕ) (hlo : 1171 ≤ n) (hN : n ≤ 1320) :
    ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime := by
  rcases Nat.lt_or_ge n 1196 with h1196 | h1196
  · exact block_1171_1195 n hlo (Nat.lt_succ_iff.mp h1196)
  rcases Nat.lt_or_ge n 1221 with h1221 | h1221
  · exact block_1196_1220 n h1196 (Nat.lt_succ_iff.mp h1221)
  rcases Nat.lt_or_ge n 1246 with h1246 | h1246
  · exact block_1221_1245 n h1221 (Nat.lt_succ_iff.mp h1246)
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact block_1246_1270 n h1246 (Nat.lt_succ_iff.mp h1271)
  rcases Nat.lt_or_ge n 1296 with h1296 | h1296
  · exact block_1271_1295 n h1271 (Nat.lt_succ_iff.mp h1296)
  exact block_1296_1320 n h1296 hN

def H1 : Prop := ∀ n : ℕ, 1170 < n → n ≤ 1320 → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

def H2 : Prop := ∀ n : ℕ, 1320 < n → ∃ x y z w : ℕ, 2 * n + 1 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2).Prime ∧ (x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 + 7 * w ^ 2 - 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1171 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1320
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a290935_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

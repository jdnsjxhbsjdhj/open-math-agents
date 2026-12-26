import OMAReductions.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a351206.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1320 (cases in [1171, 1320]). -/

namespace OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1171 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1171 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 3, 12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1172 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 2, 18, 45, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1173 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 0, 10, 35, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1174 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 3, 6, 141, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1175 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 8, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1176 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 8, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1177 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 5, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1178 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 5, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1179 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 5, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1180 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 8, 14, 86, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1181 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 8, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1182 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 8, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1183 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 0, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1184 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 1, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1185 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 1, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1186 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 1, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1187 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 2, 21, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1188 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 2, 21, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1189 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 6, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1190 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 6, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1191 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 8, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1192 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1193 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1194 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1195 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 1, 22, 101, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1196 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 0, 8, 18, 302, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1197 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 5, 8, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1198 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 8, 11, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1199 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1200 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1201 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1202 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 8, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1203 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 8, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1204 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 0, 21, 42, 1117, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1205 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 6, 11, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1206 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 1, 38, 39, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1207 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 4, 5, 22, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1208 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1209 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1210 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 10, 23, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1211 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 4, 8, 19, 397, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1212 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1213 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1214 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 5, 6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1215 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1216 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1217 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 2, 13, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1218 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 8, 9, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1219 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1220 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1221 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 9, 43, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1222 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨10, 5, 4, 17, 917, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1223 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 1, 8, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1224 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 4, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1225 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 4, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1226 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 10, 21, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1227 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 10, 21, 125, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1228 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1229 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 1, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1230 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 2, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1231 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 2, 2, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1232 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 0, 14, 21, 277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1233 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 2, 13, 100, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1234 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1235 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 3, 5, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1236 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 3, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1237 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 3, 18, 45, 275, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1238 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨8, 0, 5, 46, 291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1239 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 5, 10, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1240 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 4, 5, 7, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1241 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 8, 9, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1242 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 1, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1243 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 0, 5, 213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1244 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 9, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1245 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 4, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1246 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 4, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1247 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 3, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1248 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 4, 11, 16, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1249 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 4, 4, 5, 4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1250 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1251 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1252 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 6, 23, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1253 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 6, 23, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1254 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 3, 10, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1255 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 6, 7, 213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1256 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 8, 11, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1257 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1258 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1259 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 5, 6, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1260 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 4, 8, 10, 98, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1261 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 2, 1, 4, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1262 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 5, 8, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1263 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 5, 10, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1264 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1265 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1266 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1267 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨5, 1, 17, 29, 8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1268 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1269 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1270 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 5, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1271 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 6, 7, 213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1272 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 2, 10, 13, 95, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1273 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 3, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1274 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 3, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1275 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 2, 2, 15, 197, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1276 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 4, 13, 32, 187, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1277 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨3, 0, 8, 11, 110, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1278 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1279 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1280 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1281 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 3, 13, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1282 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 5, 1, 2, 155, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1283 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 11, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1284 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 2, 11, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1285 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 11, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1286 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 0, 10, 23, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1287 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨4, 1, 10, 23, 75, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1288 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 0, 7, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1289 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 3, 5, 9, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1290 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 2, 7, 51, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1291 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 1, 22, 29, 323, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1292 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 8, 45, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1293 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 3, 4, 4, 10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1294 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 2, 5, 5, 2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1295 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 9, 10, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1296 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 6, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1297 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 6, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1298 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 6, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1299 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 4, 11, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1300 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 12, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1301 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 12, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1302 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 4, 9, 10, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1303 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 0, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1304 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 1, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1305 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 1, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1306 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 12, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1307 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1308 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 1, 12, 5, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1309 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 3, 9, 10, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1310 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 1, 6, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1311 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 7, 10, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1312 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 6, 0, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1313 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 5, 5, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1314 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 5, 5, 3, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1315 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 0, 3, 6, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1316 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨2, 1, 3, 6, 53, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1317 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 0, 1, 28, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1318 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨6, 1, 1, 28, 395, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1319 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 0, 2, 6, 1, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * 1320 = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 :=
  ⟨1, 1, 2, 6, 1, by norm_num, by norm_num, by norm_num⟩

private theorem block_1171_1195 (n : ℕ) (hlo : 1171 ≤ n) (hhi : n ≤ 1195) :
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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
    ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2 := by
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

def H1 : Prop := ∀ n : ℕ, 1170 < n → n ≤ 1320 → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

def H2 : Prop := ∀ n : ℕ, 1320 < n → ∃ m x y z w : ℕ, 0 < m ∧ y ≤ z ∧ m ^ 4 * n = m ^ 4 * x ^ 4 + y ^ 4 + z ^ 4 + 7 * w ^ 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1171 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1320
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a351206_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

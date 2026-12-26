import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1370 (cases in [1221, 1370]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1221 : ∃ x w y : ℕ, 0 < y ∧ (1221 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1221 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1222 : ∃ x w y : ℕ, 0 < y ∧ (1222 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1222 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1223 : ∃ x w y : ℕ, 0 < y ∧ (1223 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1223 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1224 : ∃ x w y : ℕ, 0 < y ∧ (1224 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1224 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 2, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1225 : ∃ x w y : ℕ, 0 < y ∧ (1225 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1225 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1226 : ∃ x w y : ℕ, 0 < y ∧ (1226 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1226 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1227 : ∃ x w y : ℕ, 0 < y ∧ (1227 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1227 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1228 : ∃ x w y : ℕ, 0 < y ∧ (1228 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1228 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1229 : ∃ x w y : ℕ, 0 < y ∧ (1229 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1229 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1230 : ∃ x w y : ℕ, 0 < y ∧ (1230 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1230 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 2, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1231 : ∃ x w y : ℕ, 0 < y ∧ (1231 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1231 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1232 : ∃ x w y : ℕ, 0 < y ∧ (1232 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1232 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1233 : ∃ x w y : ℕ, 0 < y ∧ (1233 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1233 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 23, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1234 : ∃ x w y : ℕ, 0 < y ∧ (1234 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1234 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1235 : ∃ x w y : ℕ, 0 < y ∧ (1235 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1235 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1236 : ∃ x w y : ℕ, 0 < y ∧ (1236 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1236 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1237 : ∃ x w y : ℕ, 0 < y ∧ (1237 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1237 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1238 : ∃ x w y : ℕ, 0 < y ∧ (1238 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1238 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1239 : ∃ x w y : ℕ, 0 < y ∧ (1239 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1239 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 19, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1240 : ∃ x w y : ℕ, 0 < y ∧ (1240 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1240 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1241 : ∃ x w y : ℕ, 0 < y ∧ (1241 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1241 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 4, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1242 : ∃ x w y : ℕ, 0 < y ∧ (1242 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1242 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1243 : ∃ x w y : ℕ, 0 < y ∧ (1243 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1243 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1244 : ∃ x w y : ℕ, 0 < y ∧ (1244 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1244 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1245 : ∃ x w y : ℕ, 0 < y ∧ (1245 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1245 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 2, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1246 : ∃ x w y : ℕ, 0 < y ∧ (1246 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1246 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1247 : ∃ x w y : ℕ, 0 < y ∧ (1247 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1247 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1248 : ∃ x w y : ℕ, 0 < y ∧ (1248 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1248 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1249 : ∃ x w y : ℕ, 0 < y ∧ (1249 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1249 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1250 : ∃ x w y : ℕ, 0 < y ∧ (1250 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1250 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1251 : ∃ x w y : ℕ, 0 < y ∧ (1251 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1251 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1252 : ∃ x w y : ℕ, 0 < y ∧ (1252 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1252 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1253 : ∃ x w y : ℕ, 0 < y ∧ (1253 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1253 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1254 : ∃ x w y : ℕ, 0 < y ∧ (1254 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1254 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1255 : ∃ x w y : ℕ, 0 < y ∧ (1255 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1255 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1256 : ∃ x w y : ℕ, 0 < y ∧ (1256 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1256 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1257 : ∃ x w y : ℕ, 0 < y ∧ (1257 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1257 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1258 : ∃ x w y : ℕ, 0 < y ∧ (1258 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1258 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1259 : ∃ x w y : ℕ, 0 < y ∧ (1259 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1259 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 25, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1260 : ∃ x w y : ℕ, 0 < y ∧ (1260 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1260 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1261 : ∃ x w y : ℕ, 0 < y ∧ (1261 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1261 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1262 : ∃ x w y : ℕ, 0 < y ∧ (1262 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1262 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1263 : ∃ x w y : ℕ, 0 < y ∧ (1263 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1263 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 34, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1264 : ∃ x w y : ℕ, 0 < y ∧ (1264 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1264 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1265 : ∃ x w y : ℕ, 0 < y ∧ (1265 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1265 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1266 : ∃ x w y : ℕ, 0 < y ∧ (1266 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1266 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 13, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1267 : ∃ x w y : ℕ, 0 < y ∧ (1267 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1267 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1268 : ∃ x w y : ℕ, 0 < y ∧ (1268 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1268 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 22, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1269 : ∃ x w y : ℕ, 0 < y ∧ (1269 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1269 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1270 : ∃ x w y : ℕ, 0 < y ∧ (1270 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1270 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1271 : ∃ x w y : ℕ, 0 < y ∧ (1271 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1271 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1272 : ∃ x w y : ℕ, 0 < y ∧ (1272 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1272 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1273 : ∃ x w y : ℕ, 0 < y ∧ (1273 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1273 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1274 : ∃ x w y : ℕ, 0 < y ∧ (1274 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1274 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1275 : ∃ x w y : ℕ, 0 < y ∧ (1275 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1275 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1276 : ∃ x w y : ℕ, 0 < y ∧ (1276 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1276 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1277 : ∃ x w y : ℕ, 0 < y ∧ (1277 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1277 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1278 : ∃ x w y : ℕ, 0 < y ∧ (1278 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1278 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1279 : ∃ x w y : ℕ, 0 < y ∧ (1279 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1279 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1280 : ∃ x w y : ℕ, 0 < y ∧ (1280 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1280 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1281 : ∃ x w y : ℕ, 0 < y ∧ (1281 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1281 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1282 : ∃ x w y : ℕ, 0 < y ∧ (1282 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1282 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 34, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1283 : ∃ x w y : ℕ, 0 < y ∧ (1283 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1283 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 16, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1284 : ∃ x w y : ℕ, 0 < y ∧ (1284 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1284 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1285 : ∃ x w y : ℕ, 0 < y ∧ (1285 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1285 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1286 : ∃ x w y : ℕ, 0 < y ∧ (1286 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1286 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1287 : ∃ x w y : ℕ, 0 < y ∧ (1287 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1287 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1288 : ∃ x w y : ℕ, 0 < y ∧ (1288 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1288 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 12, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1289 : ∃ x w y : ℕ, 0 < y ∧ (1289 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1289 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 8, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1290 : ∃ x w y : ℕ, 0 < y ∧ (1290 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1290 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1291 : ∃ x w y : ℕ, 0 < y ∧ (1291 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1291 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1292 : ∃ x w y : ℕ, 0 < y ∧ (1292 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1292 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1293 : ∃ x w y : ℕ, 0 < y ∧ (1293 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1293 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1294 : ∃ x w y : ℕ, 0 < y ∧ (1294 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1294 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1295 : ∃ x w y : ℕ, 0 < y ∧ (1295 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1295 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 33, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1296 : ∃ x w y : ℕ, 0 < y ∧ (1296 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1296 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1297 : ∃ x w y : ℕ, 0 < y ∧ (1297 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1297 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1298 : ∃ x w y : ℕ, 0 < y ∧ (1298 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1298 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1299 : ∃ x w y : ℕ, 0 < y ∧ (1299 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1299 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1300 : ∃ x w y : ℕ, 0 < y ∧ (1300 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1300 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1301 : ∃ x w y : ℕ, 0 < y ∧ (1301 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1301 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1302 : ∃ x w y : ℕ, 0 < y ∧ (1302 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1302 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1303 : ∃ x w y : ℕ, 0 < y ∧ (1303 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1303 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1304 : ∃ x w y : ℕ, 0 < y ∧ (1304 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1304 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1305 : ∃ x w y : ℕ, 0 < y ∧ (1305 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1305 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 22, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1306 : ∃ x w y : ℕ, 0 < y ∧ (1306 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1306 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1307 : ∃ x w y : ℕ, 0 < y ∧ (1307 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1307 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1308 : ∃ x w y : ℕ, 0 < y ∧ (1308 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1308 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1309 : ∃ x w y : ℕ, 0 < y ∧ (1309 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1309 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1310 : ∃ x w y : ℕ, 0 < y ∧ (1310 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1310 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1311 : ∃ x w y : ℕ, 0 < y ∧ (1311 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1311 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1312 : ∃ x w y : ℕ, 0 < y ∧ (1312 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1312 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1313 : ∃ x w y : ℕ, 0 < y ∧ (1313 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1313 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1314 : ∃ x w y : ℕ, 0 < y ∧ (1314 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1314 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1315 : ∃ x w y : ℕ, 0 < y ∧ (1315 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1315 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 18, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1316 : ∃ x w y : ℕ, 0 < y ∧ (1316 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1316 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1317 : ∃ x w y : ℕ, 0 < y ∧ (1317 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1317 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1318 : ∃ x w y : ℕ, 0 < y ∧ (1318 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1318 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1319 : ∃ x w y : ℕ, 0 < y ∧ (1319 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1319 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1320 : ∃ x w y : ℕ, 0 < y ∧ (1320 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1320 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1321 : ∃ x w y : ℕ, 0 < y ∧ (1321 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1321 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1322 : ∃ x w y : ℕ, 0 < y ∧ (1322 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1322 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 36, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1323 : ∃ x w y : ℕ, 0 < y ∧ (1323 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1323 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 19, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1324 : ∃ x w y : ℕ, 0 < y ∧ (1324 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1324 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1325 : ∃ x w y : ℕ, 0 < y ∧ (1325 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1325 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1326 : ∃ x w y : ℕ, 0 < y ∧ (1326 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1326 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1327 : ∃ x w y : ℕ, 0 < y ∧ (1327 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1327 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1328 : ∃ x w y : ℕ, 0 < y ∧ (1328 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1328 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1329 : ∃ x w y : ℕ, 0 < y ∧ (1329 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1329 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1330 : ∃ x w y : ℕ, 0 < y ∧ (1330 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1330 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1331 : ∃ x w y : ℕ, 0 < y ∧ (1331 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1331 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1332 : ∃ x w y : ℕ, 0 < y ∧ (1332 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1332 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1333 : ∃ x w y : ℕ, 0 < y ∧ (1333 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1333 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1334 : ∃ x w y : ℕ, 0 < y ∧ (1334 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1334 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 35, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1335 : ∃ x w y : ℕ, 0 < y ∧ (1335 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1335 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1336 : ∃ x w y : ℕ, 0 < y ∧ (1336 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1336 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1337 : ∃ x w y : ℕ, 0 < y ∧ (1337 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1337 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1338 : ∃ x w y : ℕ, 0 < y ∧ (1338 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1338 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1339 : ∃ x w y : ℕ, 0 < y ∧ (1339 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1339 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1340 : ∃ x w y : ℕ, 0 < y ∧ (1340 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1340 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1341 : ∃ x w y : ℕ, 0 < y ∧ (1341 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1341 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1342 : ∃ x w y : ℕ, 0 < y ∧ (1342 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1342 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1343 : ∃ x w y : ℕ, 0 < y ∧ (1343 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1343 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1344 : ∃ x w y : ℕ, 0 < y ∧ (1344 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1344 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1345 : ∃ x w y : ℕ, 0 < y ∧ (1345 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1345 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1346 : ∃ x w y : ℕ, 0 < y ∧ (1346 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1346 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1347 : ∃ x w y : ℕ, 0 < y ∧ (1347 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1347 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1348 : ∃ x w y : ℕ, 0 < y ∧ (1348 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1348 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 36, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1349 : ∃ x w y : ℕ, 0 < y ∧ (1349 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1349 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1350 : ∃ x w y : ℕ, 0 < y ∧ (1350 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1350 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1351 : ∃ x w y : ℕ, 0 < y ∧ (1351 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1351 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1352 : ∃ x w y : ℕ, 0 < y ∧ (1352 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1352 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1353 : ∃ x w y : ℕ, 0 < y ∧ (1353 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1353 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1354 : ∃ x w y : ℕ, 0 < y ∧ (1354 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1354 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 15, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1355 : ∃ x w y : ℕ, 0 < y ∧ (1355 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1355 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 31, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1356 : ∃ x w y : ℕ, 0 < y ∧ (1356 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1356 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1357 : ∃ x w y : ℕ, 0 < y ∧ (1357 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1357 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1358 : ∃ x w y : ℕ, 0 < y ∧ (1358 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1358 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 33, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1359 : ∃ x w y : ℕ, 0 < y ∧ (1359 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1359 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1360 : ∃ x w y : ℕ, 0 < y ∧ (1360 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1360 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1361 : ∃ x w y : ℕ, 0 < y ∧ (1361 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1361 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1362 : ∃ x w y : ℕ, 0 < y ∧ (1362 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1362 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1363 : ∃ x w y : ℕ, 0 < y ∧ (1363 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1363 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1364 : ∃ x w y : ℕ, 0 < y ∧ (1364 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1364 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 27, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1365 : ∃ x w y : ℕ, 0 < y ∧ (1365 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1365 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1366 : ∃ x w y : ℕ, 0 < y ∧ (1366 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1366 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1367 : ∃ x w y : ℕ, 0 < y ∧ (1367 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1367 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1368 : ∃ x w y : ℕ, 0 < y ∧ (1368 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1368 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1369 : ∃ x w y : ℕ, 0 < y ∧ (1369 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1369 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1370 : ∃ x w y : ℕ, 0 < y ∧ (1370 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1370 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 1, by norm_num, Or.inl (by norm_num)⟩

private theorem block_1221_1245 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1245) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1246_1270 (n : ℕ) (hlo : 1246 ≤ n) (hhi : n ≤ 1270) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1271_1295 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1295) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1296_1320 (n : ℕ) (hlo : 1296 ≤ n) (hhi : n ≤ 1320) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370

private theorem of_range (n : ℕ) (hlo : 1221 ≤ n) (hN : n ≤ 1370) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 1246 with h1246 | h1246
  · exact block_1221_1245 n hlo (Nat.lt_succ_iff.mp h1246) h0
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact block_1246_1270 n h1246 (Nat.lt_succ_iff.mp h1271) h0
  rcases Nat.lt_or_ge n 1296 with h1296 | h1296
  · exact block_1271_1295 n h1271 (Nat.lt_succ_iff.mp h1296) h0
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact block_1296_1320 n h1296 (Nat.lt_succ_iff.mp h1321) h0
  rcases Nat.lt_or_ge n 1346 with h1346 | h1346
  · exact block_1321_1345 n h1321 (Nat.lt_succ_iff.mp h1346) h0
  exact block_1346_1370 n h1346 hN h0

def H1 : Prop := ∀ n : ℕ, 1220 < n → n ≤ 1370 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1370 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1221 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1370
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

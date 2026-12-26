import OMAReductions.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a249113.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1370 (cases in [1221, 1370]). -/

namespace OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1221 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1221 + k₁ * (k₁ + 1) / 2).Prime ∧ (1221 + k₂ * (k₂ + 1) / 2).Prime ∧ (1221 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1222 + k₁ * (k₁ + 1) / 2).Prime ∧ (1222 + k₂ * (k₂ + 1) / 2).Prime ∧ (1222 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1223 + k₁ * (k₁ + 1) / 2).Prime ∧ (1223 + k₂ * (k₂ + 1) / 2).Prime ∧ (1223 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1224 + k₁ * (k₁ + 1) / 2).Prime ∧ (1224 + k₂ * (k₂ + 1) / 2).Prime ∧ (1224 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1225 + k₁ * (k₁ + 1) / 2).Prime ∧ (1225 + k₂ * (k₂ + 1) / 2).Prime ∧ (1225 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1226 + k₁ * (k₁ + 1) / 2).Prime ∧ (1226 + k₂ * (k₂ + 1) / 2).Prime ∧ (1226 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 33, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1227 + k₁ * (k₁ + 1) / 2).Prime ∧ (1227 + k₂ * (k₂ + 1) / 2).Prime ∧ (1227 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 31, 55, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1228 + k₁ * (k₁ + 1) / 2).Prime ∧ (1228 + k₂ * (k₂ + 1) / 2).Prime ∧ (1228 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1229 + k₁ * (k₁ + 1) / 2).Prime ∧ (1229 + k₂ * (k₂ + 1) / 2).Prime ∧ (1229 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 20, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1230 + k₁ * (k₁ + 1) / 2).Prime ∧ (1230 + k₂ * (k₂ + 1) / 2).Prime ∧ (1230 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1231 + k₁ * (k₁ + 1) / 2).Prime ∧ (1231 + k₂ * (k₂ + 1) / 2).Prime ∧ (1231 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 7, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1232 + k₁ * (k₁ + 1) / 2).Prime ∧ (1232 + k₂ * (k₂ + 1) / 2).Prime ∧ (1232 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 26, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1233 + k₁ * (k₁ + 1) / 2).Prime ∧ (1233 + k₂ * (k₂ + 1) / 2).Prime ∧ (1233 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1234 + k₁ * (k₁ + 1) / 2).Prime ∧ (1234 + k₂ * (k₂ + 1) / 2).Prime ∧ (1234 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1235 + k₁ * (k₁ + 1) / 2).Prime ∧ (1235 + k₂ * (k₂ + 1) / 2).Prime ∧ (1235 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 23, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1236 + k₁ * (k₁ + 1) / 2).Prime ∧ (1236 + k₂ * (k₂ + 1) / 2).Prime ∧ (1236 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1237 + k₁ * (k₁ + 1) / 2).Prime ∧ (1237 + k₂ * (k₂ + 1) / 2).Prime ∧ (1237 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1238 + k₁ * (k₁ + 1) / 2).Prime ∧ (1238 + k₂ * (k₂ + 1) / 2).Prime ∧ (1238 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1239 + k₁ * (k₁ + 1) / 2).Prime ∧ (1239 + k₂ * (k₂ + 1) / 2).Prime ∧ (1239 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1240 + k₁ * (k₁ + 1) / 2).Prime ∧ (1240 + k₂ * (k₂ + 1) / 2).Prime ∧ (1240 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨21, 22, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1241 + k₁ * (k₁ + 1) / 2).Prime ∧ (1241 + k₂ * (k₂ + 1) / 2).Prime ∧ (1241 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1242 + k₁ * (k₁ + 1) / 2).Prime ∧ (1242 + k₂ * (k₂ + 1) / 2).Prime ∧ (1242 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1243 + k₁ * (k₁ + 1) / 2).Prime ∧ (1243 + k₂ * (k₂ + 1) / 2).Prime ∧ (1243 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1244 + k₁ * (k₁ + 1) / 2).Prime ∧ (1244 + k₂ * (k₂ + 1) / 2).Prime ∧ (1244 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 9, 30, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1245 + k₁ * (k₁ + 1) / 2).Prime ∧ (1245 + k₂ * (k₂ + 1) / 2).Prime ∧ (1245 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 31, 91, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1246 + k₁ * (k₁ + 1) / 2).Prime ∧ (1246 + k₂ * (k₂ + 1) / 2).Prime ∧ (1246 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1247 + k₁ * (k₁ + 1) / 2).Prime ∧ (1247 + k₂ * (k₂ + 1) / 2).Prime ∧ (1247 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 15, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1248 + k₁ * (k₁ + 1) / 2).Prime ∧ (1248 + k₂ * (k₂ + 1) / 2).Prime ∧ (1248 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1249 + k₁ * (k₁ + 1) / 2).Prime ∧ (1249 + k₂ * (k₂ + 1) / 2).Prime ∧ (1249 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1250 + k₁ * (k₁ + 1) / 2).Prime ∧ (1250 + k₂ * (k₂ + 1) / 2).Prime ∧ (1250 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨21, 26, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1251 + k₁ * (k₁ + 1) / 2).Prime ∧ (1251 + k₂ * (k₂ + 1) / 2).Prime ∧ (1251 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1252 + k₁ * (k₁ + 1) / 2).Prime ∧ (1252 + k₂ * (k₂ + 1) / 2).Prime ∧ (1252 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1253 + k₁ * (k₁ + 1) / 2).Prime ∧ (1253 + k₂ * (k₂ + 1) / 2).Prime ∧ (1253 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1254 + k₁ * (k₁ + 1) / 2).Prime ∧ (1254 + k₂ * (k₂ + 1) / 2).Prime ∧ (1254 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 70, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1255 + k₁ * (k₁ + 1) / 2).Prime ∧ (1255 + k₂ * (k₂ + 1) / 2).Prime ∧ (1255 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1256 + k₁ * (k₁ + 1) / 2).Prime ∧ (1256 + k₂ * (k₂ + 1) / 2).Prime ∧ (1256 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1257 + k₁ * (k₁ + 1) / 2).Prime ∧ (1257 + k₂ * (k₂ + 1) / 2).Prime ∧ (1257 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1258 + k₁ * (k₁ + 1) / 2).Prime ∧ (1258 + k₂ * (k₂ + 1) / 2).Prime ∧ (1258 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1259 + k₁ * (k₁ + 1) / 2).Prime ∧ (1259 + k₂ * (k₂ + 1) / 2).Prime ∧ (1259 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨24, 27, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1260 + k₁ * (k₁ + 1) / 2).Prime ∧ (1260 + k₂ * (k₂ + 1) / 2).Prime ∧ (1260 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨46, 58, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1261 + k₁ * (k₁ + 1) / 2).Prime ∧ (1261 + k₂ * (k₂ + 1) / 2).Prime ∧ (1261 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1262 + k₁ * (k₁ + 1) / 2).Prime ∧ (1262 + k₂ * (k₂ + 1) / 2).Prime ∧ (1262 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1263 + k₁ * (k₁ + 1) / 2).Prime ∧ (1263 + k₂ * (k₂ + 1) / 2).Prime ∧ (1263 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1264 + k₁ * (k₁ + 1) / 2).Prime ∧ (1264 + k₂ * (k₂ + 1) / 2).Prime ∧ (1264 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 10, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1265 + k₁ * (k₁ + 1) / 2).Prime ∧ (1265 + k₂ * (k₂ + 1) / 2).Prime ∧ (1265 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 36, 47, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1266 + k₁ * (k₁ + 1) / 2).Prime ∧ (1266 + k₂ * (k₂ + 1) / 2).Prime ∧ (1266 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 34, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1267 + k₁ * (k₁ + 1) / 2).Prime ∧ (1267 + k₂ * (k₂ + 1) / 2).Prime ∧ (1267 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1268 + k₁ * (k₁ + 1) / 2).Prime ∧ (1268 + k₂ * (k₂ + 1) / 2).Prime ∧ (1268 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1269 + k₁ * (k₁ + 1) / 2).Prime ∧ (1269 + k₂ * (k₂ + 1) / 2).Prime ∧ (1269 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1270 + k₁ * (k₁ + 1) / 2).Prime ∧ (1270 + k₂ * (k₂ + 1) / 2).Prime ∧ (1270 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1271 + k₁ * (k₁ + 1) / 2).Prime ∧ (1271 + k₂ * (k₂ + 1) / 2).Prime ∧ (1271 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1272 + k₁ * (k₁ + 1) / 2).Prime ∧ (1272 + k₂ * (k₂ + 1) / 2).Prime ∧ (1272 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1273 + k₁ * (k₁ + 1) / 2).Prime ∧ (1273 + k₂ * (k₂ + 1) / 2).Prime ∧ (1273 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1274 + k₁ * (k₁ + 1) / 2).Prime ∧ (1274 + k₂ * (k₂ + 1) / 2).Prime ∧ (1274 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 9, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1275 + k₁ * (k₁ + 1) / 2).Prime ∧ (1275 + k₂ * (k₂ + 1) / 2).Prime ∧ (1275 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 43, 76, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1276 + k₁ * (k₁ + 1) / 2).Prime ∧ (1276 + k₂ * (k₂ + 1) / 2).Prime ∧ (1276 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1277 + k₁ * (k₁ + 1) / 2).Prime ∧ (1277 + k₂ * (k₂ + 1) / 2).Prime ∧ (1277 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1278 + k₁ * (k₁ + 1) / 2).Prime ∧ (1278 + k₂ * (k₂ + 1) / 2).Prime ∧ (1278 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1279 + k₁ * (k₁ + 1) / 2).Prime ∧ (1279 + k₂ * (k₂ + 1) / 2).Prime ∧ (1279 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1280 + k₁ * (k₁ + 1) / 2).Prime ∧ (1280 + k₂ * (k₂ + 1) / 2).Prime ∧ (1280 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1281 + k₁ * (k₁ + 1) / 2).Prime ∧ (1281 + k₂ * (k₂ + 1) / 2).Prime ∧ (1281 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 19, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1282 + k₁ * (k₁ + 1) / 2).Prime ∧ (1282 + k₂ * (k₂ + 1) / 2).Prime ∧ (1282 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1283 + k₁ * (k₁ + 1) / 2).Prime ∧ (1283 + k₂ * (k₂ + 1) / 2).Prime ∧ (1283 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1284 + k₁ * (k₁ + 1) / 2).Prime ∧ (1284 + k₂ * (k₂ + 1) / 2).Prime ∧ (1284 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨25, 34, 37, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1285 + k₁ * (k₁ + 1) / 2).Prime ∧ (1285 + k₂ * (k₂ + 1) / 2).Prime ∧ (1285 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 8, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1286 + k₁ * (k₁ + 1) / 2).Prime ∧ (1286 + k₂ * (k₂ + 1) / 2).Prime ∧ (1286 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1287 + k₁ * (k₁ + 1) / 2).Prime ∧ (1287 + k₂ * (k₂ + 1) / 2).Prime ∧ (1287 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1288 + k₁ * (k₁ + 1) / 2).Prime ∧ (1288 + k₂ * (k₂ + 1) / 2).Prime ∧ (1288 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1289 + k₁ * (k₁ + 1) / 2).Prime ∧ (1289 + k₂ * (k₂ + 1) / 2).Prime ∧ (1289 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1290 + k₁ * (k₁ + 1) / 2).Prime ∧ (1290 + k₂ * (k₂ + 1) / 2).Prime ∧ (1290 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1291 + k₁ * (k₁ + 1) / 2).Prime ∧ (1291 + k₂ * (k₂ + 1) / 2).Prime ∧ (1291 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 7, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1292 + k₁ * (k₁ + 1) / 2).Prime ∧ (1292 + k₂ * (k₂ + 1) / 2).Prime ∧ (1292 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 21, 41, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1293 + k₁ * (k₁ + 1) / 2).Prime ∧ (1293 + k₂ * (k₂ + 1) / 2).Prime ∧ (1293 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 7, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1294 + k₁ * (k₁ + 1) / 2).Prime ∧ (1294 + k₂ * (k₂ + 1) / 2).Prime ∧ (1294 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1295 + k₁ * (k₁ + 1) / 2).Prime ∧ (1295 + k₂ * (k₂ + 1) / 2).Prime ∧ (1295 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1296 + k₁ * (k₁ + 1) / 2).Prime ∧ (1296 + k₂ * (k₂ + 1) / 2).Prime ∧ (1296 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1297 + k₁ * (k₁ + 1) / 2).Prime ∧ (1297 + k₂ * (k₂ + 1) / 2).Prime ∧ (1297 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 4, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1298 + k₁ * (k₁ + 1) / 2).Prime ∧ (1298 + k₂ * (k₂ + 1) / 2).Prime ∧ (1298 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 6, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1299 + k₁ * (k₁ + 1) / 2).Prime ∧ (1299 + k₂ * (k₂ + 1) / 2).Prime ∧ (1299 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 19, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1300 + k₁ * (k₁ + 1) / 2).Prime ∧ (1300 + k₂ * (k₂ + 1) / 2).Prime ∧ (1300 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1301 + k₁ * (k₁ + 1) / 2).Prime ∧ (1301 + k₂ * (k₂ + 1) / 2).Prime ∧ (1301 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1302 + k₁ * (k₁ + 1) / 2).Prime ∧ (1302 + k₂ * (k₂ + 1) / 2).Prime ∧ (1302 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 25, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1303 + k₁ * (k₁ + 1) / 2).Prime ∧ (1303 + k₂ * (k₂ + 1) / 2).Prime ∧ (1303 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1304 + k₁ * (k₁ + 1) / 2).Prime ∧ (1304 + k₂ * (k₂ + 1) / 2).Prime ∧ (1304 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1305 + k₁ * (k₁ + 1) / 2).Prime ∧ (1305 + k₂ * (k₂ + 1) / 2).Prime ∧ (1305 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 43, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1306 + k₁ * (k₁ + 1) / 2).Prime ∧ (1306 + k₂ * (k₂ + 1) / 2).Prime ∧ (1306 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1307 + k₁ * (k₁ + 1) / 2).Prime ∧ (1307 + k₂ * (k₂ + 1) / 2).Prime ∧ (1307 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 15, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1308 + k₁ * (k₁ + 1) / 2).Prime ∧ (1308 + k₂ * (k₂ + 1) / 2).Prime ∧ (1308 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 37, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1309 + k₁ * (k₁ + 1) / 2).Prime ∧ (1309 + k₂ * (k₂ + 1) / 2).Prime ∧ (1309 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1310 + k₁ * (k₁ + 1) / 2).Prime ∧ (1310 + k₂ * (k₂ + 1) / 2).Prime ∧ (1310 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨18, 33, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1311 + k₁ * (k₁ + 1) / 2).Prime ∧ (1311 + k₂ * (k₂ + 1) / 2).Prime ∧ (1311 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1312 + k₁ * (k₁ + 1) / 2).Prime ∧ (1312 + k₂ * (k₂ + 1) / 2).Prime ∧ (1312 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 10, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1313 + k₁ * (k₁ + 1) / 2).Prime ∧ (1313 + k₂ * (k₂ + 1) / 2).Prime ∧ (1313 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1314 + k₁ * (k₁ + 1) / 2).Prime ∧ (1314 + k₂ * (k₂ + 1) / 2).Prime ∧ (1314 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨22, 37, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1315 + k₁ * (k₁ + 1) / 2).Prime ∧ (1315 + k₂ * (k₂ + 1) / 2).Prime ∧ (1315 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1316 + k₁ * (k₁ + 1) / 2).Prime ∧ (1316 + k₂ * (k₂ + 1) / 2).Prime ∧ (1316 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1317 + k₁ * (k₁ + 1) / 2).Prime ∧ (1317 + k₂ * (k₂ + 1) / 2).Prime ∧ (1317 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 16, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1318 + k₁ * (k₁ + 1) / 2).Prime ∧ (1318 + k₂ * (k₂ + 1) / 2).Prime ∧ (1318 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 2, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1319 + k₁ * (k₁ + 1) / 2).Prime ∧ (1319 + k₂ * (k₂ + 1) / 2).Prime ∧ (1319 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 24, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1320 + k₁ * (k₁ + 1) / 2).Prime ∧ (1320 + k₂ * (k₂ + 1) / 2).Prime ∧ (1320 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 73, 82, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1321 + k₁ * (k₁ + 1) / 2).Prime ∧ (1321 + k₂ * (k₂ + 1) / 2).Prime ∧ (1321 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1322 + k₁ * (k₁ + 1) / 2).Prime ∧ (1322 + k₂ * (k₂ + 1) / 2).Prime ∧ (1322 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1323 + k₁ * (k₁ + 1) / 2).Prime ∧ (1323 + k₂ * (k₂ + 1) / 2).Prime ∧ (1323 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 40, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1324 + k₁ * (k₁ + 1) / 2).Prime ∧ (1324 + k₂ * (k₂ + 1) / 2).Prime ∧ (1324 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 14, 29, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1325 + k₁ * (k₁ + 1) / 2).Prime ∧ (1325 + k₂ * (k₂ + 1) / 2).Prime ∧ (1325 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 23, 68, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1326 + k₁ * (k₁ + 1) / 2).Prime ∧ (1326 + k₂ * (k₂ + 1) / 2).Prime ∧ (1326 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 10, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1327 + k₁ * (k₁ + 1) / 2).Prime ∧ (1327 + k₂ * (k₂ + 1) / 2).Prime ∧ (1327 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨15, 24, 28, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1328 + k₁ * (k₁ + 1) / 2).Prime ∧ (1328 + k₂ * (k₂ + 1) / 2).Prime ∧ (1328 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 14, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1329 + k₁ * (k₁ + 1) / 2).Prime ∧ (1329 + k₂ * (k₂ + 1) / 2).Prime ∧ (1329 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨52, 67, 100, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1330 + k₁ * (k₁ + 1) / 2).Prime ∧ (1330 + k₂ * (k₂ + 1) / 2).Prime ∧ (1330 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨17, 22, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1331 + k₁ * (k₁ + 1) / 2).Prime ∧ (1331 + k₂ * (k₂ + 1) / 2).Prime ∧ (1331 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1332 + k₁ * (k₁ + 1) / 2).Prime ∧ (1332 + k₂ * (k₂ + 1) / 2).Prime ∧ (1332 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 49, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1333 + k₁ * (k₁ + 1) / 2).Prime ∧ (1333 + k₂ * (k₂ + 1) / 2).Prime ∧ (1333 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1334 + k₁ * (k₁ + 1) / 2).Prime ∧ (1334 + k₂ * (k₂ + 1) / 2).Prime ∧ (1334 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨14, 17, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1335 + k₁ * (k₁ + 1) / 2).Prime ∧ (1335 + k₂ * (k₂ + 1) / 2).Prime ∧ (1335 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 31, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1336 + k₁ * (k₁ + 1) / 2).Prime ∧ (1336 + k₂ * (k₂ + 1) / 2).Prime ∧ (1336 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 13, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1337 + k₁ * (k₁ + 1) / 2).Prime ∧ (1337 + k₂ * (k₂ + 1) / 2).Prime ∧ (1337 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨8, 23, 24, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1338 + k₁ * (k₁ + 1) / 2).Prime ∧ (1338 + k₂ * (k₂ + 1) / 2).Prime ∧ (1338 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 25, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1339 + k₁ * (k₁ + 1) / 2).Prime ∧ (1339 + k₂ * (k₂ + 1) / 2).Prime ∧ (1339 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 15, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1340 + k₁ * (k₁ + 1) / 2).Prime ∧ (1340 + k₂ * (k₂ + 1) / 2).Prime ∧ (1340 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨6, 17, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1341 + k₁ * (k₁ + 1) / 2).Prime ∧ (1341 + k₂ * (k₂ + 1) / 2).Prime ∧ (1341 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 28, 40, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1342 + k₁ * (k₁ + 1) / 2).Prime ∧ (1342 + k₂ * (k₂ + 1) / 2).Prime ∧ (1342 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 14, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1343 + k₁ * (k₁ + 1) / 2).Prime ∧ (1343 + k₂ * (k₂ + 1) / 2).Prime ∧ (1343 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨11, 20, 23, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1344 + k₁ * (k₁ + 1) / 2).Prime ∧ (1344 + k₂ * (k₂ + 1) / 2).Prime ∧ (1344 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 22, 25, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1345 + k₁ * (k₁ + 1) / 2).Prime ∧ (1345 + k₂ * (k₂ + 1) / 2).Prime ∧ (1345 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 8, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1346 + k₁ * (k₁ + 1) / 2).Prime ∧ (1346 + k₂ * (k₂ + 1) / 2).Prime ∧ (1346 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1347 + k₁ * (k₁ + 1) / 2).Prime ∧ (1347 + k₂ * (k₂ + 1) / 2).Prime ∧ (1347 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨16, 28, 43, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1348 + k₁ * (k₁ + 1) / 2).Prime ∧ (1348 + k₂ * (k₂ + 1) / 2).Prime ∧ (1348 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 14, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1349 + k₁ * (k₁ + 1) / 2).Prime ∧ (1349 + k₂ * (k₂ + 1) / 2).Prime ∧ (1349 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 20, 32, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1350 + k₁ * (k₁ + 1) / 2).Prime ∧ (1350 + k₂ * (k₂ + 1) / 2).Prime ∧ (1350 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨37, 58, 73, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1351 + k₁ * (k₁ + 1) / 2).Prime ∧ (1351 + k₂ * (k₂ + 1) / 2).Prime ∧ (1351 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 12, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1352 + k₁ * (k₁ + 1) / 2).Prime ∧ (1352 + k₂ * (k₂ + 1) / 2).Prime ∧ (1352 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨5, 6, 18, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1353 + k₁ * (k₁ + 1) / 2).Prime ∧ (1353 + k₂ * (k₂ + 1) / 2).Prime ∧ (1353 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨7, 16, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1354 + k₁ * (k₁ + 1) / 2).Prime ∧ (1354 + k₂ * (k₂ + 1) / 2).Prime ∧ (1354 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨9, 10, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1355 + k₁ * (k₁ + 1) / 2).Prime ∧ (1355 + k₂ * (k₂ + 1) / 2).Prime ∧ (1355 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 12, 27, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1356 + k₁ * (k₁ + 1) / 2).Prime ∧ (1356 + k₂ * (k₂ + 1) / 2).Prime ∧ (1356 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 22, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1357 + k₁ * (k₁ + 1) / 2).Prime ∧ (1357 + k₂ * (k₂ + 1) / 2).Prime ∧ (1357 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 11, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1358 + k₁ * (k₁ + 1) / 2).Prime ∧ (1358 + k₂ * (k₂ + 1) / 2).Prime ∧ (1358 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 5, 17, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1359 + k₁ * (k₁ + 1) / 2).Prime ∧ (1359 + k₂ * (k₂ + 1) / 2).Prime ∧ (1359 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨19, 40, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1360 + k₁ * (k₁ + 1) / 2).Prime ∧ (1360 + k₂ * (k₂ + 1) / 2).Prime ∧ (1360 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 6, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1361 + k₁ * (k₁ + 1) / 2).Prime ∧ (1361 + k₂ * (k₂ + 1) / 2).Prime ∧ (1361 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 12, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1362 + k₁ * (k₁ + 1) / 2).Prime ∧ (1362 + k₂ * (k₂ + 1) / 2).Prime ∧ (1362 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨13, 61, 70, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1363 + k₁ * (k₁ + 1) / 2).Prime ∧ (1363 + k₂ * (k₂ + 1) / 2).Prime ∧ (1363 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨4, 8, 11, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1364 + k₁ * (k₁ + 1) / 2).Prime ∧ (1364 + k₂ * (k₂ + 1) / 2).Prime ∧ (1364 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 9, 42, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1365 + k₁ * (k₁ + 1) / 2).Prime ∧ (1365 + k₂ * (k₂ + 1) / 2).Prime ∧ (1365 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨31, 43, 67, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1366 + k₁ * (k₁ + 1) / 2).Prime ∧ (1366 + k₂ * (k₂ + 1) / 2).Prime ∧ (1366 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨1, 5, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1367 + k₁ * (k₁ + 1) / 2).Prime ∧ (1367 + k₂ * (k₂ + 1) / 2).Prime ∧ (1367 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨3, 11, 15, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1368 + k₁ * (k₁ + 1) / 2).Prime ∧ (1368 + k₂ * (k₂ + 1) / 2).Prime ∧ (1368 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨10, 13, 22, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1369 + k₁ * (k₁ + 1) / 2).Prime ∧ (1369 + k₂ * (k₂ + 1) / 2).Prime ∧ (1369 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨12, 15, 19, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (1370 + k₁ * (k₁ + 1) / 2).Prime ∧ (1370 + k₂ * (k₂ + 1) / 2).Prime ∧ (1370 + k₃ * (k₃ + 1) / 2).Prime :=
  ⟨2, 17, 21, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1221_1245 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1245) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1246_1270 (n : ℕ) (hlo : 1246 ≤ n) (hhi : n ≤ 1270) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1271_1295 (n : ℕ) (hlo : 1271 ≤ n) (hhi : n ≤ 1295) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1296_1320 (n : ℕ) (hlo : 1296 ≤ n) (hhi : n ≤ 1320) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

private theorem of_range (n : ℕ) (hlo : 1221 ≤ n) (hN : n ≤ 1370) (h0 : 1 ≤ n) :
    ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 1220 < n → n ≤ 1370 → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

def H2 : Prop := ∀ n : ℕ, 1370 < n → 1 ≤ n → ∃ k₁ k₂ k₃ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ k₂ < k₃ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime ∧ (n + k₃ * (k₃ + 1) / 2).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1221 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1370
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a249113_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

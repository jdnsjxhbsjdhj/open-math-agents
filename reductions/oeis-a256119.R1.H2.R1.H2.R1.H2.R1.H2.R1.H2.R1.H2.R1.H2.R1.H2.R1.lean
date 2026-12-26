import OMAReductions.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256119.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1370 (cases in [1221, 1370]). -/

namespace OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1221 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1221 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1222 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1222 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨727, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1223 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1223 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨347, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1224 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1224 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1225 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1225 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨349, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1226 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1226 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1227 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1227 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1228 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1228 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨491, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1229 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1229 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨353, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1230 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1230 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨929, Or.inr ⟨by norm_num, by decide⟩, -14, by norm_num⟩
private theorem exists_1231 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1231 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1232 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1232 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨887, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1233 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1233 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1234 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1234 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨127, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1235 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1235 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1236 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1236 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨431, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1237 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1237 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1238 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1238 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1239 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1239 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨797, Or.inr ⟨by norm_num, by decide⟩, -17, by norm_num⟩
private theorem exists_1240 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1240 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨503, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1241 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1241 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨569, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1242 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1242 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨691, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1243 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1243 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1244 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1244 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1245 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1245 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨853, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_1246 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1246 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨139, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1247 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1247 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, 27, by norm_num⟩
private theorem exists_1248 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1248 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨443, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1249 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1249 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1250 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1250 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1251 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1251 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1252 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1252 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨701, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1253 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1253 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨643, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1254 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1254 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1255 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1255 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨379, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1256 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1256 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1257 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1257 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1258 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1258 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨151, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1259 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1259 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1260 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1260 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1261 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1261 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1262 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1262 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨457, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1263 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1263 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1264 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1264 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨157, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1265 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1265 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨389, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1266 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1266 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1267 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1267 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1268 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1268 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨241, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1269 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1269 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1270 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1270 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1271 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1271 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨599, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1272 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1272 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨467, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1273 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1273 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1274 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1274 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1275 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1275 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨883, Or.inr ⟨by norm_num, by decide⟩, -16, by norm_num⟩
private theorem exists_1276 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1276 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -29, by norm_num⟩
private theorem exists_1277 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1277 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1278 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1278 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1279 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1279 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1280 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1280 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1281 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1281 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1282 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1282 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨787, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1283 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1283 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨7, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1284 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1284 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1285 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1285 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨409, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1286 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1286 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1287 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1287 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨11, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1288 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1288 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨181, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1289 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1289 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨13, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1290 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1290 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨263, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1291 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1291 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨101, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1292 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1292 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨487, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1293 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1293 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨17, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1294 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1294 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨557, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1295 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1295 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨19, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1296 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1296 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨269, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1297 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1297 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨107, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1298 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1298 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨191, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1299 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1299 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨23, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1300 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1300 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨193, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1301 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1301 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨691, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1302 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1302 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨751, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1303 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1303 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨113, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1304 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1304 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨197, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1305 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1305 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨29, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1306 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1306 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨199, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1307 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1307 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨31, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1308 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1308 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨281, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1309 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1309 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨359, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1310 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1310 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨283, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1311 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1311 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨701, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1312 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1312 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨761, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1313 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1313 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨37, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1314 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1314 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨509, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1315 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1315 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨439, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1316 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1316 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨821, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1317 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1317 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨41, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1318 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1318 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨211, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1319 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1319 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨43, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1320 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1320 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨293, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1321 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1321 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨131, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1322 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1322 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨827, Or.inr ⟨by norm_num, by decide⟩, -18, by norm_num⟩
private theorem exists_1323 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1323 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨47, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1324 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1324 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨587, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1325 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1325 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨449, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1326 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1326 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨521, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1327 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1327 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨137, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1328 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1328 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨523, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1329 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1329 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨53, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1330 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1330 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨223, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1331 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1331 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨659, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1332 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1332 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1031, Or.inr ⟨by norm_num, by decide⟩, -14, by norm_num⟩
private theorem exists_1333 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1333 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨383, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1334 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1334 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨227, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1335 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1335 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨59, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1336 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1336 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨229, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1337 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1337 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨61, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1338 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1338 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨311, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1339 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1339 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨149, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1340 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1340 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨233, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1341 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1341 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨151, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1342 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1342 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨997, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1343 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1343 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨67, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1344 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1344 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨317, Or.inr ⟨by norm_num, by decide⟩, -26, by norm_num⟩
private theorem exists_1345 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1345 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨673, Or.inr ⟨by norm_num, by decide⟩, -21, by norm_num⟩
private theorem exists_1346 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1346 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨239, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1347 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1347 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨71, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1348 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1348 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨241, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1349 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1349 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨73, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1350 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1350 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨613, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1351 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1351 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨401, Or.inr ⟨by norm_num, by decide⟩, -25, by norm_num⟩
private theorem exists_1352 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1352 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨547, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1353 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1353 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨163, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1354 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1354 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨617, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1355 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1355 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨79, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1356 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1356 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨619, Or.inr ⟨by norm_num, by decide⟩, -22, by norm_num⟩
private theorem exists_1357 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1357 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨167, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1358 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1358 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨251, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1359 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1359 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨83, Or.inr ⟨by norm_num, by decide⟩, -29, by norm_num⟩
private theorem exists_1360 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1360 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨809, Or.inr ⟨by norm_num, by decide⟩, -19, by norm_num⟩
private theorem exists_1361 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1361 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨751, Or.inr ⟨by norm_num, by decide⟩, -20, by norm_num⟩
private theorem exists_1362 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1362 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨557, Or.inr ⟨by norm_num, by decide⟩, -23, by norm_num⟩
private theorem exists_1363 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1363 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨173, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1364 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1364 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨257, Or.inr ⟨by norm_num, by decide⟩, -27, by norm_num⟩
private theorem exists_1365 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1365 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨0, Or.inl rfl, -30, by norm_num⟩
private theorem exists_1366 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1366 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨1021, Or.inr ⟨by norm_num, by decide⟩, -15, by norm_num⟩
private theorem exists_1367 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1367 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨491, Or.inr ⟨by norm_num, by decide⟩, -24, by norm_num⟩
private theorem exists_1368 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1368 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨3, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩
private theorem exists_1369 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1369 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨179, Or.inr ⟨by norm_num, by decide⟩, -28, by norm_num⟩
private theorem exists_1370 : ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (1370 : ℤ) = 2 * p + k * (3 * k - 1) :=
  ⟨5, Or.inr ⟨by norm_num, by decide⟩, -30, by norm_num⟩

private theorem block_1221_1245 (n : ℕ) (hlo : 1221 ≤ n) (hhi : n ≤ 1245) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
private theorem block_1321_1345 (n : ℕ) (hlo : 1321 ≤ n) (hhi : n ≤ 1345) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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
private theorem block_1346_1370 (n : ℕ) (hlo : 1346 ≤ n) (hhi : n ≤ 1370) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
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

private theorem of_range (n : ℕ) (hlo : 1221 ≤ n) (hN : n ≤ 1370) :
    ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1) := by
  rcases Nat.lt_or_ge n 1246 with h1246 | h1246
  · exact block_1221_1245 n hlo (Nat.lt_succ_iff.mp h1246)
  rcases Nat.lt_or_ge n 1271 with h1271 | h1271
  · exact block_1246_1270 n h1246 (Nat.lt_succ_iff.mp h1271)
  rcases Nat.lt_or_ge n 1296 with h1296 | h1296
  · exact block_1271_1295 n h1271 (Nat.lt_succ_iff.mp h1296)
  rcases Nat.lt_or_ge n 1321 with h1321 | h1321
  · exact block_1296_1320 n h1296 (Nat.lt_succ_iff.mp h1321)
  rcases Nat.lt_or_ge n 1346 with h1346 | h1346
  · exact block_1321_1345 n h1321 (Nat.lt_succ_iff.mp h1346)
  exact block_1346_1370 n h1346 hN

def H1 : Prop := ∀ n : ℕ, 1220 < n → n ≤ 1370 → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

def H2 : Prop := ∀ n : ℕ, 1370 < n → ∃ p : ℕ, (p = 0 ∨ (p.Prime ∧ Odd p)) ∧ ∃ k : ℤ, 2 * (n : ℤ) = 2 * p + k * (3 * k - 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1221 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1370
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256119_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

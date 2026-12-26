import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1201 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1202 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1202 :=
  ⟨2, by norm_num, ![19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1203 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1203 :=
  ⟨3, by norm_num, ![11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1204 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1204 :=
  ⟨4, by norm_num, ![5, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1205 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1205 :=
  ⟨5, by norm_num, ![5, 5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1206 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1206 :=
  ⟨3, by norm_num, ![2, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1207 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1207 :=
  ⟨4, by norm_num, ![2, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1208 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1208 :=
  ⟨5, by norm_num, ![2, 5, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1209 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1209 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1210 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1210 :=
  ⟨4, by norm_num, ![2, 2, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1211 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1211 :=
  ⟨3, by norm_num, ![3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1212 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1212 :=
  ⟨4, by norm_num, ![3, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1213 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1213 :=
  ⟨5, by norm_num, ![3, 5, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1214 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1214 :=
  ⟨5, by norm_num, ![2, 2, 2, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1215 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1215 :=
  ⟨4, by norm_num, ![2, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1216 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1216 :=
  ⟨5, by norm_num, ![2, 3, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1217 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1217 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1218 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1218 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1219 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1219 :=
  ⟨5, by norm_num, ![2, 2, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1220 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1220 :=
  ⟨4, by norm_num, ![3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1221 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1221 :=
  ⟨5, by norm_num, ![3, 3, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1222 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1222 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1223 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1223 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1224 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1224 :=
  ⟨5, by norm_num, ![2, 3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1225 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1225 :=
  ⟨6, by norm_num, ![2, 3, 3, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1226 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1226 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 13, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1227 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1227 :=
  ⟨3, by norm_num, ![5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1228 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1228 :=
  ⟨4, by norm_num, ![5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1229 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1229 :=
  ⟨5, by norm_num, ![3, 3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1230 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1230 :=
  ⟨6, by norm_num, ![3, 3, 3, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1231 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1231 :=
  ⟨4, by norm_num, ![2, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1232 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1232 :=
  ⟨5, by norm_num, ![2, 5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1233 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1233 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1234 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1234 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1235 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1235 :=
  ⟨5, by norm_num, ![2, 2, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1236 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1236 :=
  ⟨4, by norm_num, ![3, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1237 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1237 :=
  ⟨5, by norm_num, ![3, 5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1238 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1238 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1239 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1239 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1240 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1240 :=
  ⟨5, by norm_num, ![2, 3, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1241 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1241 :=
  ⟨6, by norm_num, ![2, 3, 5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1242 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1242 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1243 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1243 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1244 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1244 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1245 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1245 :=
  ⟨5, by norm_num, ![3, 3, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1246 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1246 :=
  ⟨6, by norm_num, ![3, 3, 5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1247 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1247 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1248 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1248 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1249 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1249 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1250 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1250 :=
  ⟨2, by norm_num, ![17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1251 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1251 :=
  ⟨3, by norm_num, ![7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1252 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1252 :=
  ⟨4, by norm_num, ![5, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1253 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1253 :=
  ⟨5, by norm_num, ![5, 5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1254 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1254 :=
  ⟨3, by norm_num, ![2, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1255 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1255 :=
  ⟨4, by norm_num, ![2, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1256 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1256 :=
  ⟨5, by norm_num, ![2, 5, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1257 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1257 :=
  ⟨6, by norm_num, ![2, 5, 5, 11, 11, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1258 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1258 :=
  ⟨4, by norm_num, ![2, 2, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1259 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1259 :=
  ⟨3, by norm_num, ![3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1260 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1260 :=
  ⟨4, by norm_num, ![3, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1261 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1261 :=
  ⟨5, by norm_num, ![3, 5, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1262 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1262 :=
  ⟨5, by norm_num, ![2, 2, 2, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1263 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1263 :=
  ⟨4, by norm_num, ![2, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1264 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1264 :=
  ⟨5, by norm_num, ![2, 3, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1265 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1265 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1266 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1266 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1267 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1267 :=
  ⟨5, by norm_num, ![2, 2, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1268 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1268 :=
  ⟨4, by norm_num, ![3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1269 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1269 :=
  ⟨5, by norm_num, ![3, 3, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1270 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1270 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1271 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1271 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1272 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1272 :=
  ⟨5, by norm_num, ![2, 3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1273 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1273 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1274 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1274 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1275 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1275 :=
  ⟨3, by norm_num, ![5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1276 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1276 :=
  ⟨4, by norm_num, ![5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1277 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1277 :=
  ⟨5, by norm_num, ![3, 3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1278 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1278 :=
  ⟨6, by norm_num, ![3, 3, 3, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1279 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1279 :=
  ⟨4, by norm_num, ![2, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1280 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1280 :=
  ⟨5, by norm_num, ![2, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1281 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1281 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1282 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1282 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1283 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1283 :=
  ⟨5, by norm_num, ![2, 2, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1284 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1284 :=
  ⟨4, by norm_num, ![3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1285 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1285 :=
  ⟨5, by norm_num, ![3, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1286 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1286 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1287 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1287 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1288 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1288 :=
  ⟨5, by norm_num, ![2, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1289 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1289 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1290 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1290 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1291 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1291 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1292 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1292 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1293 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1293 :=
  ⟨5, by norm_num, ![3, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1294 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1294 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1295 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1295 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1296 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1296 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1297 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1297 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1298 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1298 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1299 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1299 :=
  ⟨3, by norm_num, ![7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1300 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1300 :=
  ⟨4, by norm_num, ![5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1301 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1301 :=
  ⟨5, by norm_num, ![5, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1302 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1302 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1303 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1303 :=
  ⟨4, by norm_num, ![2, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1304 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1304 :=
  ⟨5, by norm_num, ![2, 5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1305 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1305 :=
  ⟨6, by norm_num, ![2, 5, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1306 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1306 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1307 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1307 :=
  ⟨5, by norm_num, ![2, 2, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1308 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1308 :=
  ⟨4, by norm_num, ![3, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1309 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1309 :=
  ⟨5, by norm_num, ![3, 5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1310 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1310 :=
  ⟨6, by norm_num, ![3, 5, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1311 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1311 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1312 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1312 :=
  ⟨5, by norm_num, ![2, 3, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1313 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1313 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1314 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1314 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1315 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1315 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1316 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1316 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1317 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1317 :=
  ⟨5, by norm_num, ![3, 3, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1318 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1318 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1319 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1319 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 7, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1320 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1320 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1321 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1321 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1322 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1322 :=
  ⟨2, by norm_num, ![19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1323 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1323 :=
  ⟨3, by norm_num, ![11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1324 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1324 :=
  ⟨4, by norm_num, ![5, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1325 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1325 :=
  ⟨5, by norm_num, ![5, 5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1326 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1326 :=
  ⟨3, by norm_num, ![2, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1327 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1327 :=
  ⟨4, by norm_num, ![2, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1328 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1328 :=
  ⟨5, by norm_num, ![2, 5, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1329 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1329 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1330 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1330 :=
  ⟨4, by norm_num, ![2, 2, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1331 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1331 :=
  ⟨3, by norm_num, ![3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1332 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1332 :=
  ⟨4, by norm_num, ![3, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1333 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1333 :=
  ⟨5, by norm_num, ![3, 5, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1334 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1334 :=
  ⟨5, by norm_num, ![2, 2, 2, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1335 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1335 :=
  ⟨4, by norm_num, ![2, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1336 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1336 :=
  ⟨5, by norm_num, ![2, 3, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1337 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1337 :=
  ⟨6, by norm_num, ![2, 3, 5, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1338 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1338 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1339 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1339 :=
  ⟨5, by norm_num, ![2, 2, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1340 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1340 :=
  ⟨4, by norm_num, ![3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1341 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1341 :=
  ⟨5, by norm_num, ![3, 3, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1342 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1342 :=
  ⟨6, by norm_num, ![3, 3, 5, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1343 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1343 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1344 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1344 :=
  ⟨5, by norm_num, ![2, 3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1345 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1345 :=
  ⟨6, by norm_num, ![2, 3, 3, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1346 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1346 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 7, 17, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1347 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1347 :=
  ⟨3, by norm_num, ![5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1348 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1348 :=
  ⟨4, by norm_num, ![5, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1349 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1349 :=
  ⟨5, by norm_num, ![3, 3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1350 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1350 :=
  ⟨6, by norm_num, ![3, 3, 3, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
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
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n hlo (Nat.lt_succ_iff.mp h1226)
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276)
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301)
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326)
  exact block_1326_1350 n h1326 hN

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1350 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

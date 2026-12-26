import OMAReductions.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a316141.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a316141

private theorem exists_1201 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1201 :=
  ⟨1193, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1202 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1202 :=
  ⟨1201, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1203 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1203 :=
  ⟨881, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1204 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1204 :=
  ⟨1201, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1205 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1205 :=
  ⟨1201, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1206 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1206 :=
  ⟨1201, 5, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1207 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1207 :=
  ⟨1201, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1208 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1208 :=
  ⟨1201, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1209 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1209 :=
  ⟨887, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1210 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1210 :=
  ⟨1181, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1211 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1211 :=
  ⟨1193, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1212 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1212 :=
  ⟨1201, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1213 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1213 :=
  ⟨1061, 3, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1214 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1214 :=
  ⟨1213, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1215 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1215 :=
  ⟨1213, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1216 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1216 :=
  ⟨1213, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1217 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1217 :=
  ⟨1213, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1218 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1218 :=
  ⟨1217, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1219 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1219 :=
  ⟨1201, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1220 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1220 :=
  ⟨1217, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1221 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1221 :=
  ⟨1217, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1222 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1222 :=
  ⟨1193, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1223 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1223 :=
  ⟨1217, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1224 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1224 :=
  ⟨1223, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1225 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1225 :=
  ⟨1223, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1226 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1226 :=
  ⟨1223, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1227 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1227 :=
  ⟨1223, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1228 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1228 :=
  ⟨1217, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1229 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1229 :=
  ⟨1153, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1230 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1230 :=
  ⟨1229, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1231 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1231 :=
  ⟨1213, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1232 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1232 :=
  ⟨1231, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1233 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1233 :=
  ⟨1229, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1234 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1234 :=
  ⟨1231, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1235 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1235 :=
  ⟨1231, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1236 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1236 :=
  ⟨1229, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1237 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1237 :=
  ⟨1231, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1238 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1238 :=
  ⟨1237, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1239 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1239 :=
  ⟨1163, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1240 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1240 :=
  ⟨1237, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1241 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1241 :=
  ⟨1237, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1242 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1242 :=
  ⟨1231, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1243 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1243 :=
  ⟨1237, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1244 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1244 :=
  ⟨1237, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1245 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1245 :=
  ⟨1237, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1246 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1246 :=
  ⟨1217, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1247 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1247 :=
  ⟨1229, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1248 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1248 :=
  ⟨1237, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1249 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1249 :=
  ⟨1231, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1250 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1250 :=
  ⟨1249, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1251 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1251 :=
  ⟨929, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1252 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1252 :=
  ⟨1249, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1253 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1253 :=
  ⟨1249, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1254 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1254 :=
  ⟨733, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1255 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1255 :=
  ⟨1237, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1256 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1256 :=
  ⟨1249, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1257 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1257 :=
  ⟨1181, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1258 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1258 :=
  ⟨1229, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1259 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1259 :=
  ⟨937, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1260 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1260 :=
  ⟨1259, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1261 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1261 :=
  ⟨1259, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1262 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1262 :=
  ⟨1259, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1263 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1263 :=
  ⟨1259, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1264 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1264 :=
  ⟨1217, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1265 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1265 :=
  ⟨1259, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1266 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1266 :=
  ⟨1259, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1267 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1267 :=
  ⟨1249, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1268 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1268 :=
  ⟨1069, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1269 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1269 :=
  ⟨1193, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1270 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1270 :=
  ⟨1259, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1271 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1271 :=
  ⟨1249, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1272 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1272 :=
  ⟨751, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1273 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1273 :=
  ⟨1259, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1274 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1274 :=
  ⟨1151, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1275 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1275 :=
  ⟨953, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1276 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1276 :=
  ⟨1229, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1277 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1277 :=
  ⟨1259, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1278 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1278 :=
  ⟨1277, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1279 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1279 :=
  ⟨1277, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1280 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1280 :=
  ⟨1279, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1281 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1281 :=
  ⟨1277, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1282 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1282 :=
  ⟨1279, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1283 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1283 :=
  ⟨1279, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1284 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1284 :=
  ⟨1283, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1285 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1285 :=
  ⟨1283, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1286 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1286 :=
  ⟨1283, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1287 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1287 :=
  ⟨1283, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1288 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1288 :=
  ⟨1277, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1289 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1289 :=
  ⟨1213, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1290 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1290 :=
  ⟨1289, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1291 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1291 :=
  ⟨1289, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1292 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1292 :=
  ⟨1291, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1293 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1293 :=
  ⟨1289, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1294 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1294 :=
  ⟨1291, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1295 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1295 :=
  ⟨1291, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1296 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1296 :=
  ⟨1289, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1297 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1297 :=
  ⟨1279, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1298 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1298 :=
  ⟨1297, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1299 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1299 :=
  ⟨1223, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1300 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1300 :=
  ⟨1297, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1301 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1301 :=
  ⟨1297, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1302 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1302 :=
  ⟨1301, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1303 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1303 :=
  ⟨1301, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1304 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1304 :=
  ⟨1303, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1305 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1305 :=
  ⟨1301, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1306 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1306 :=
  ⟨1303, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1307 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1307 :=
  ⟨1303, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1308 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1308 :=
  ⟨1307, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1309 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1309 :=
  ⟨1291, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1310 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1310 :=
  ⟨1307, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1311 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1311 :=
  ⟨1307, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1312 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1312 :=
  ⟨1301, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1313 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1313 :=
  ⟨1237, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1314 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1314 :=
  ⟨1307, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1315 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1315 :=
  ⟨1297, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1316 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1316 :=
  ⟨1193, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1317 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1317 :=
  ⟨1303, 3, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1318 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1318 :=
  ⟨1307, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1319 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1319 :=
  ⟨1301, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1320 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1320 :=
  ⟨1319, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1321 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1321 :=
  ⟨1303, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1322 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1322 :=
  ⟨1321, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1323 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1323 :=
  ⟨1319, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1324 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1324 :=
  ⟨1321, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1325 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1325 :=
  ⟨1321, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1326 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1326 :=
  ⟨1319, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1327 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1327 :=
  ⟨1321, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1328 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1328 :=
  ⟨1327, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1329 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1329 :=
  ⟨1327, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1330 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1330 :=
  ⟨1327, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1331 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1331 :=
  ⟨1327, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1332 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1332 :=
  ⟨1321, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1333 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1333 :=
  ⟨1327, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1334 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1334 :=
  ⟨1327, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1335 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1335 :=
  ⟨1259, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1336 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1336 :=
  ⟨1307, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1337 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1337 :=
  ⟨1319, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1338 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1338 :=
  ⟨1327, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1339 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1339 :=
  ⟨1321, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1340 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1340 :=
  ⟨1217, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1341 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1341 :=
  ⟨1019, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1342 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1342 :=
  ⟨821, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1343 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1343 :=
  ⟨1021, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1344 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1344 :=
  ⟨1297, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1345 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1345 :=
  ⟨1327, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1346 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1346 :=
  ⟨1223, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1347 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1347 :=
  ⟨1289, 3, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1348 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1348 :=
  ⟨1319, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1349 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1349 :=
  ⟨1327, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1350 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1350 :=
  ⟨1321, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop := ∀ n : ℕ, 1350 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

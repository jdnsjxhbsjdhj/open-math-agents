import OMAReductions.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303934.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 (_h1 : 1 < 1201) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1201 = p + 2 ^ k + 5 ^ m :=
  ⟨2399, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1202 (_h1 : 1 < 1202) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1202 = p + 2 ^ k + 5 ^ m :=
  ⟨2399, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1203 (_h1 : 1 < 1203) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1203 = p + 2 ^ k + 5 ^ m :=
  ⟨2389, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1204 (_h1 : 1 < 1204) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1204 = p + 2 ^ k + 5 ^ m :=
  ⟨359, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1205 (_h1 : 1 < 1205) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1205 = p + 2 ^ k + 5 ^ m :=
  ⟨2393, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1206 (_h1 : 1 < 1206) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1206 = p + 2 ^ k + 5 ^ m :=
  ⟨2347, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1207 (_h1 : 1 < 1207) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1207 = p + 2 ^ k + 5 ^ m :=
  ⟨2411, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1208 (_h1 : 1 < 1208) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1208 = p + 2 ^ k + 5 ^ m :=
  ⟨2411, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1209 (_h1 : 1 < 1209) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1209 = p + 2 ^ k + 5 ^ m :=
  ⟨2161, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1210 (_h1 : 1 < 1210) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1210 = p + 2 ^ k + 5 ^ m :=
  ⟨2417, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1211 (_h1 : 1 < 1211) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1211 = p + 2 ^ k + 5 ^ m :=
  ⟨2417, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1212 (_h1 : 1 < 1212) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1212 = p + 2 ^ k + 5 ^ m :=
  ⟨2417, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1213 (_h1 : 1 < 1213) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1213 = p + 2 ^ k + 5 ^ m :=
  ⟨2423, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1214 (_h1 : 1 < 1214) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1214 = p + 2 ^ k + 5 ^ m :=
  ⟨2423, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1215 (_h1 : 1 < 1215) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1215 = p + 2 ^ k + 5 ^ m :=
  ⟨2423, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1216 (_h1 : 1 < 1216) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1216 = p + 2 ^ k + 5 ^ m :=
  ⟨2399, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1217 (_h1 : 1 < 1217) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1217 = p + 2 ^ k + 5 ^ m :=
  ⟨2417, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1218 (_h1 : 1 < 1218) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1218 = p + 2 ^ k + 5 ^ m :=
  ⟨2371, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1219 (_h1 : 1 < 1219) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1219 = p + 2 ^ k + 5 ^ m :=
  ⟨2309, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1220 (_h1 : 1 < 1220) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1220 = p + 2 ^ k + 5 ^ m :=
  ⟨2437, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1221 (_h1 : 1 < 1221) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1221 = p + 2 ^ k + 5 ^ m :=
  ⟨2437, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1222 (_h1 : 1 < 1222) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1222 = p + 2 ^ k + 5 ^ m :=
  ⟨2441, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1223 (_h1 : 1 < 1223) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1223 = p + 2 ^ k + 5 ^ m :=
  ⟨2441, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1224 (_h1 : 1 < 1224) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1224 = p + 2 ^ k + 5 ^ m :=
  ⟨2383, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1225 (_h1 : 1 < 1225) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1225 = p + 2 ^ k + 5 ^ m :=
  ⟨2447, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1226 (_h1 : 1 < 1226) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1226 = p + 2 ^ k + 5 ^ m :=
  ⟨2447, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1227 (_h1 : 1 < 1227) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1227 = p + 2 ^ k + 5 ^ m :=
  ⟨2437, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1228 (_h1 : 1 < 1228) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1228 = p + 2 ^ k + 5 ^ m :=
  ⟨2423, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1229 (_h1 : 1 < 1229) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1229 = p + 2 ^ k + 5 ^ m :=
  ⟨2441, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1230 (_h1 : 1 < 1230) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1230 = p + 2 ^ k + 5 ^ m :=
  ⟨2203, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1231 (_h1 : 1 < 1231) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1231 = p + 2 ^ k + 5 ^ m :=
  ⟨2459, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1232 (_h1 : 1 < 1232) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1232 = p + 2 ^ k + 5 ^ m :=
  ⟨2459, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1233 (_h1 : 1 < 1233) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1233 = p + 2 ^ k + 5 ^ m :=
  ⟨2459, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1234 (_h1 : 1 < 1234) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1234 = p + 2 ^ k + 5 ^ m :=
  ⟨2339, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1235 (_h1 : 1 < 1235) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1235 = p + 2 ^ k + 5 ^ m :=
  ⟨2467, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1236 (_h1 : 1 < 1236) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1236 = p + 2 ^ k + 5 ^ m :=
  ⟨2467, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1237 (_h1 : 1 < 1237) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1237 = p + 2 ^ k + 5 ^ m :=
  ⟨2441, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1238 (_h1 : 1 < 1238) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1238 = p + 2 ^ k + 5 ^ m :=
  ⟨2473, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1239 (_h1 : 1 < 1239) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1239 = p + 2 ^ k + 5 ^ m :=
  ⟨2473, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1240 (_h1 : 1 < 1240) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1240 = p + 2 ^ k + 5 ^ m :=
  ⟨2477, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1241 (_h1 : 1 < 1241) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1241 = p + 2 ^ k + 5 ^ m :=
  ⟨2477, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1242 (_h1 : 1 < 1242) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1242 = p + 2 ^ k + 5 ^ m :=
  ⟨2467, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1243 (_h1 : 1 < 1243) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1243 = p + 2 ^ k + 5 ^ m :=
  ⟨2357, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1244 (_h1 : 1 < 1244) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1244 = p + 2 ^ k + 5 ^ m :=
  ⟨2423, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1245 (_h1 : 1 < 1245) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1245 = p + 2 ^ k + 5 ^ m :=
  ⟨2473, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1246 (_h1 : 1 < 1246) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1246 = p + 2 ^ k + 5 ^ m :=
  ⟨2459, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1247 (_h1 : 1 < 1247) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1247 = p + 2 ^ k + 5 ^ m :=
  ⟨2477, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1248 (_h1 : 1 < 1248) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1248 = p + 2 ^ k + 5 ^ m :=
  ⟨2239, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1249 (_h1 : 1 < 1249) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1249 = p + 2 ^ k + 5 ^ m :=
  ⟨449, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1250 (_h1 : 1 < 1250) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1250 = p + 2 ^ k + 5 ^ m :=
  ⟨2467, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1251 (_h1 : 1 < 1251) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1251 = p + 2 ^ k + 5 ^ m :=
  ⟨2437, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1252 (_h1 : 1 < 1252) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1252 = p + 2 ^ k + 5 ^ m :=
  ⟨2467, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_1253 (_h1 : 1 < 1253) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1253 = p + 2 ^ k + 5 ^ m :=
  ⟨2503, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1254 (_h1 : 1 < 1254) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1254 = p + 2 ^ k + 5 ^ m :=
  ⟨2503, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1255 (_h1 : 1 < 1255) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1255 = p + 2 ^ k + 5 ^ m :=
  ⟨2477, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1256 (_h1 : 1 < 1256) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1256 = p + 2 ^ k + 5 ^ m :=
  ⟨2447, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1257 (_h1 : 1 < 1257) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1257 = p + 2 ^ k + 5 ^ m :=
  ⟨2477, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_1258 (_h1 : 1 < 1258) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1258 = p + 2 ^ k + 5 ^ m :=
  ⟨467, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1259 (_h1 : 1 < 1259) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1259 = p + 2 ^ k + 5 ^ m :=
  ⟨2389, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1260 (_h1 : 1 < 1260) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1260 = p + 2 ^ k + 5 ^ m :=
  ⟨2503, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1261 (_h1 : 1 < 1261) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1261 = p + 2 ^ k + 5 ^ m :=
  ⟨2393, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1262 (_h1 : 1 < 1262) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1262 = p + 2 ^ k + 5 ^ m :=
  ⟨2521, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1263 (_h1 : 1 < 1263) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1263 = p + 2 ^ k + 5 ^ m :=
  ⟨2521, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1264 (_h1 : 1 < 1264) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1264 = p + 2 ^ k + 5 ^ m :=
  ⟨2399, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1265 (_h1 : 1 < 1265) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1265 = p + 2 ^ k + 5 ^ m :=
  ⟨2273, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1266 (_h1 : 1 < 1266) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1266 = p + 2 ^ k + 5 ^ m :=
  ⟨2467, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1267 (_h1 : 1 < 1267) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1267 = p + 2 ^ k + 5 ^ m :=
  ⟨2531, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1268 (_h1 : 1 < 1268) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1268 = p + 2 ^ k + 5 ^ m :=
  ⟨2531, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1269 (_h1 : 1 < 1269) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1269 = p + 2 ^ k + 5 ^ m :=
  ⟨2521, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1270 (_h1 : 1 < 1270) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1270 = p + 2 ^ k + 5 ^ m :=
  ⟨2411, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1271 (_h1 : 1 < 1271) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1271 = p + 2 ^ k + 5 ^ m :=
  ⟨2539, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1272 (_h1 : 1 < 1272) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1272 = p + 2 ^ k + 5 ^ m :=
  ⟨2539, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1273 (_h1 : 1 < 1273) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1273 = p + 2 ^ k + 5 ^ m :=
  ⟨2543, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1274 (_h1 : 1 < 1274) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1274 = p + 2 ^ k + 5 ^ m :=
  ⟨2543, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1275 (_h1 : 1 < 1275) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1275 = p + 2 ^ k + 5 ^ m :=
  ⟨2293, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1276 (_h1 : 1 < 1276) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1276 = p + 2 ^ k + 5 ^ m :=
  ⟨2549, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1277 (_h1 : 1 < 1277) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1277 = p + 2 ^ k + 5 ^ m :=
  ⟨2551, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1278 (_h1 : 1 < 1278) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1278 = p + 2 ^ k + 5 ^ m :=
  ⟨2551, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1279 (_h1 : 1 < 1279) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1279 = p + 2 ^ k + 5 ^ m :=
  ⟨509, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1280 (_h1 : 1 < 1280) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1280 = p + 2 ^ k + 5 ^ m :=
  ⟨2557, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1281 (_h1 : 1 < 1281) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1281 = p + 2 ^ k + 5 ^ m :=
  ⟨2557, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1282 (_h1 : 1 < 1282) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1282 = p + 2 ^ k + 5 ^ m :=
  ⟨2531, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1283 (_h1 : 1 < 1283) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1283 = p + 2 ^ k + 5 ^ m :=
  ⟨2549, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1284 (_h1 : 1 < 1284) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1284 = p + 2 ^ k + 5 ^ m :=
  ⟨2551, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1285 (_h1 : 1 < 1285) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1285 = p + 2 ^ k + 5 ^ m :=
  ⟨2441, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1286 (_h1 : 1 < 1286) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1286 = p + 2 ^ k + 5 ^ m :=
  ⟨2539, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1287 (_h1 : 1 < 1287) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1287 = p + 2 ^ k + 5 ^ m :=
  ⟨2557, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1288 (_h1 : 1 < 1288) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1288 = p + 2 ^ k + 5 ^ m :=
  ⟨2543, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1289 (_h1 : 1 < 1289) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1289 = p + 2 ^ k + 5 ^ m :=
  ⟨2557, 4, 1, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 1 = 21 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 7).squarefree⟩), by norm_num⟩
private theorem exists_1290 (_h1 : 1 < 1290) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1290 = p + 2 ^ k + 5 ^ m :=
  ⟨2543, 5, 1, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 1 = 37 by norm_num]; exact (by norm_num : Nat.Prime 37).squarefree), by norm_num⟩
private theorem exists_1291 (_h1 : 1 < 1291) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1291 = p + 2 ^ k + 5 ^ m :=
  ⟨2579, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1292 (_h1 : 1 < 1292) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1292 = p + 2 ^ k + 5 ^ m :=
  ⟨2579, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1293 (_h1 : 1 < 1293) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1293 = p + 2 ^ k + 5 ^ m :=
  ⟨2521, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1294 (_h1 : 1 < 1294) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1294 = p + 2 ^ k + 5 ^ m :=
  ⟨2459, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1295 (_h1 : 1 < 1295) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1295 = p + 2 ^ k + 5 ^ m :=
  ⟨2557, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1296 (_h1 : 1 < 1296) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1296 = p + 2 ^ k + 5 ^ m :=
  ⟨2579, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1297 (_h1 : 1 < 1297) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1297 = p + 2 ^ k + 5 ^ m :=
  ⟨2591, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1298 (_h1 : 1 < 1298) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1298 = p + 2 ^ k + 5 ^ m :=
  ⟨2593, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1299 (_h1 : 1 < 1299) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1299 = p + 2 ^ k + 5 ^ m :=
  ⟨2593, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1300 (_h1 : 1 < 1300) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1300 = p + 2 ^ k + 5 ^ m :=
  ⟨2593, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1301 (_h1 : 1 < 1301) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1301 = p + 2 ^ k + 5 ^ m :=
  ⟨2473, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1302 (_h1 : 1 < 1302) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1302 = p + 2 ^ k + 5 ^ m :=
  ⟨2539, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1303 (_h1 : 1 < 1303) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1303 = p + 2 ^ k + 5 ^ m :=
  ⟨2477, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1304 (_h1 : 1 < 1304) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1304 = p + 2 ^ k + 5 ^ m :=
  ⟨2591, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1305 (_h1 : 1 < 1305) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1305 = p + 2 ^ k + 5 ^ m :=
  ⟨2593, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1306 (_h1 : 1 < 1306) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1306 = p + 2 ^ k + 5 ^ m :=
  ⟨2609, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1307 (_h1 : 1 < 1307) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1307 = p + 2 ^ k + 5 ^ m :=
  ⟨2609, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1308 (_h1 : 1 < 1308) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1308 = p + 2 ^ k + 5 ^ m :=
  ⟨2551, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1309 (_h1 : 1 < 1309) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1309 = p + 2 ^ k + 5 ^ m :=
  ⟨569, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1310 (_h1 : 1 < 1310) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1310 = p + 2 ^ k + 5 ^ m :=
  ⟨2617, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1311 (_h1 : 1 < 1311) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1311 = p + 2 ^ k + 5 ^ m :=
  ⟨2617, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1312 (_h1 : 1 < 1312) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1312 = p + 2 ^ k + 5 ^ m :=
  ⟨2621, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1313 (_h1 : 1 < 1313) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1313 = p + 2 ^ k + 5 ^ m :=
  ⟨2621, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1314 (_h1 : 1 < 1314) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1314 = p + 2 ^ k + 5 ^ m :=
  ⟨2371, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1315 (_h1 : 1 < 1315) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1315 = p + 2 ^ k + 5 ^ m :=
  ⟨2617, 3, 1, by norm_num, (by rw [show (2 : ℕ) ^ 3 + 5 ^ 1 = 13 by norm_num]; exact (by norm_num : Nat.Prime 13).squarefree), by norm_num⟩
private theorem exists_1316 (_h1 : 1 < 1316) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1316 = p + 2 ^ k + 5 ^ m :=
  ⟨2503, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1317 (_h1 : 1 < 1317) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1317 = p + 2 ^ k + 5 ^ m :=
  ⟨2617, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩
private theorem exists_1318 (_h1 : 1 < 1318) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1318 = p + 2 ^ k + 5 ^ m :=
  ⟨2633, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1319 (_h1 : 1 < 1319) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1319 = p + 2 ^ k + 5 ^ m :=
  ⟨2633, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1320 (_h1 : 1 < 1320) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1320 = p + 2 ^ k + 5 ^ m :=
  ⟨2383, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1321 (_h1 : 1 < 1321) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1321 = p + 2 ^ k + 5 ^ m :=
  ⟨2609, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1322 (_h1 : 1 < 1322) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1322 = p + 2 ^ k + 5 ^ m :=
  ⟨2579, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1323 (_h1 : 1 < 1323) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1323 = p + 2 ^ k + 5 ^ m :=
  ⟨2389, 8, 0, by norm_num, (by rw [show (2 : ℕ) ^ 8 + 5 ^ 0 = 257 by norm_num]; exact (by norm_num : Nat.Prime 257).squarefree), by norm_num⟩
private theorem exists_1324 (_h1 : 1 < 1324) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1324 = p + 2 ^ k + 5 ^ m :=
  ⟨599, 11, 0, by norm_num, (by rw [show (2 : ℕ) ^ 11 + 5 ^ 0 = 2049 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 683).squarefree⟩), by norm_num⟩
private theorem exists_1325 (_h1 : 1 < 1325) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1325 = p + 2 ^ k + 5 ^ m :=
  ⟨2647, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1326 (_h1 : 1 < 1326) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1326 = p + 2 ^ k + 5 ^ m :=
  ⟨2647, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1327 (_h1 : 1 < 1327) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1327 = p + 2 ^ k + 5 ^ m :=
  ⟨2621, 5, 0, by norm_num, (by rw [show (2 : ℕ) ^ 5 + 5 ^ 0 = 33 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩), by norm_num⟩
private theorem exists_1328 (_h1 : 1 < 1328) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1328 = p + 2 ^ k + 5 ^ m :=
  ⟨2591, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1329 (_h1 : 1 < 1329) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1329 = p + 2 ^ k + 5 ^ m :=
  ⟨2593, 6, 0, by norm_num, (by rw [show (2 : ℕ) ^ 6 + 5 ^ 0 = 65 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 13).squarefree⟩), by norm_num⟩
private theorem exists_1330 (_h1 : 1 < 1330) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1330 = p + 2 ^ k + 5 ^ m :=
  ⟨2657, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1331 (_h1 : 1 < 1331) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1331 = p + 2 ^ k + 5 ^ m :=
  ⟨2659, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1332 (_h1 : 1 < 1332) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1332 = p + 2 ^ k + 5 ^ m :=
  ⟨2659, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1333 (_h1 : 1 < 1333) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1333 = p + 2 ^ k + 5 ^ m :=
  ⟨2663, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1334 (_h1 : 1 < 1334) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1334 = p + 2 ^ k + 5 ^ m :=
  ⟨2663, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1335 (_h1 : 1 < 1335) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1335 = p + 2 ^ k + 5 ^ m :=
  ⟨2663, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1336 (_h1 : 1 < 1336) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1336 = p + 2 ^ k + 5 ^ m :=
  ⟨2543, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1337 (_h1 : 1 < 1337) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1337 = p + 2 ^ k + 5 ^ m :=
  ⟨2671, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1338 (_h1 : 1 < 1338) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1338 = p + 2 ^ k + 5 ^ m :=
  ⟨2671, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1339 (_h1 : 1 < 1339) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1339 = p + 2 ^ k + 5 ^ m :=
  ⟨2549, 7, 0, by norm_num, (by rw [show (2 : ℕ) ^ 7 + 5 ^ 0 = 129 by norm_num]; exact (Nat.squarefree_mul (by decide)).mpr ⟨(by norm_num : Nat.Prime 3).squarefree, (by norm_num : Nat.Prime 43).squarefree⟩), by norm_num⟩
private theorem exists_1340 (_h1 : 1 < 1340) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1340 = p + 2 ^ k + 5 ^ m :=
  ⟨2677, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1341 (_h1 : 1 < 1341) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1341 = p + 2 ^ k + 5 ^ m :=
  ⟨2677, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1342 (_h1 : 1 < 1342) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1342 = p + 2 ^ k + 5 ^ m :=
  ⟨2677, 1, 1, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 1 = 7 by norm_num]; exact (by norm_num : Nat.Prime 7).squarefree), by norm_num⟩
private theorem exists_1343 (_h1 : 1 < 1343) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1343 = p + 2 ^ k + 5 ^ m :=
  ⟨2683, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1344 (_h1 : 1 < 1344) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1344 = p + 2 ^ k + 5 ^ m :=
  ⟨2683, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1345 (_h1 : 1 < 1345) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1345 = p + 2 ^ k + 5 ^ m :=
  ⟨2687, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1346 (_h1 : 1 < 1346) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1346 = p + 2 ^ k + 5 ^ m :=
  ⟨2689, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1347 (_h1 : 1 < 1347) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1347 = p + 2 ^ k + 5 ^ m :=
  ⟨2689, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1348 (_h1 : 1 < 1348) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1348 = p + 2 ^ k + 5 ^ m :=
  ⟨2693, 1, 0, by norm_num, (by rw [show (2 : ℕ) ^ 1 + 5 ^ 0 = 3 by norm_num]; exact (by norm_num : Nat.Prime 3).squarefree), by norm_num⟩
private theorem exists_1349 (_h1 : 1 < 1349) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1349 = p + 2 ^ k + 5 ^ m :=
  ⟨2693, 2, 0, by norm_num, (by rw [show (2 : ℕ) ^ 2 + 5 ^ 0 = 5 by norm_num]; exact (by norm_num : Nat.Prime 5).squarefree), by norm_num⟩
private theorem exists_1350 (_h1 : 1 < 1350) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * 1350 = p + 2 ^ k + 5 ^ m :=
  ⟨2683, 4, 0, by norm_num, (by rw [show (2 : ℕ) ^ 4 + 5 ^ 0 = 17 by norm_num]; exact (by norm_num : Nat.Prime 17).squarefree), by norm_num⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
  · exact exists_1260 h0
  · exact exists_1261 h0
  · exact exists_1262 h0
  · exact exists_1263 h0
  · exact exists_1264 h0
  · exact exists_1265 h0
  · exact exists_1266 h0
  · exact exists_1267 h0
  · exact exists_1268 h0
  · exact exists_1269 h0
  · exact exists_1270 h0
  · exact exists_1271 h0
  · exact exists_1272 h0
  · exact exists_1273 h0
  · exact exists_1274 h0
  · exact exists_1275 h0
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
  · exact exists_1285 h0
  · exact exists_1286 h0
  · exact exists_1287 h0
  · exact exists_1288 h0
  · exact exists_1289 h0
  · exact exists_1290 h0
  · exact exists_1291 h0
  · exact exists_1292 h0
  · exact exists_1293 h0
  · exact exists_1294 h0
  · exact exists_1295 h0
  · exact exists_1296 h0
  · exact exists_1297 h0
  · exact exists_1298 h0
  · exact exists_1299 h0
  · exact exists_1300 h0
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
  · exact exists_1305 h0
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
  · exact exists_1310 h0
  · exact exists_1311 h0
  · exact exists_1312 h0
  · exact exists_1313 h0
  · exact exists_1314 h0
  · exact exists_1315 h0
  · exact exists_1316 h0
  · exact exists_1317 h0
  · exact exists_1318 h0
  · exact exists_1319 h0
  · exact exists_1320 h0
  · exact exists_1321 h0
  · exact exists_1322 h0
  · exact exists_1323 h0
  · exact exists_1324 h0
  · exact exists_1325 h0
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  interval_cases n
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
  · exact exists_1330 h0
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
  · exact exists_1335 h0
  · exact exists_1336 h0
  · exact exists_1337 h0
  · exact exists_1338 h0
  · exact exists_1339 h0
  · exact exists_1340 h0
  · exact exists_1341 h0
  · exact exists_1342 h0
  · exact exists_1343 h0
  · exact exists_1344 h0
  · exact exists_1345 h0
  · exact exists_1346 h0
  · exact exists_1347 h0
  · exact exists_1348 h0
  · exact exists_1349 h0
  · exact exists_1350 h0

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : 1 < n) :
    ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m := by
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n hlo (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge n 1301 with h1301 | h1301
  · exact block_1276_1300 n h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n h1301 (Nat.lt_succ_iff.mp h1326) h0
  exact block_1326_1350 n h1326 hN h0

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

def H2 : Prop := ∀ n : ℕ, 1350 < n → 1 < n → ∃ p k m : ℕ, p.Prime ∧ Squarefree (2 ^ k + 5 ^ m) ∧ 2 * n = p + 2 ^ k + 5 ^ m

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303934_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

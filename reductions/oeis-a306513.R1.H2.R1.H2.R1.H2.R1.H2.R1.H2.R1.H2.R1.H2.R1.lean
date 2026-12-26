import OMAReductions.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a306513.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1201 := by
  refine ⟨5, 2399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2399)]
private theorem exists_1202 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1202 := by
  refine ⟨7, 2399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2399)]
private theorem exists_1203 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1203 := by
  refine ⟨19, 2389, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2389)]
private theorem exists_1204 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1204 := by
  refine ⟨11, 2399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2399)]
private theorem exists_1205 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1205 := by
  refine ⟨13, 2399, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2399)]
private theorem exists_1206 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1206 := by
  refine ⟨3, 2411, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2411)]
private theorem exists_1207 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1207 := by
  refine ⟨5, 2411, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2411)]
private theorem exists_1208 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1208 := by
  refine ⟨7, 2411, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2411)]
private theorem exists_1209 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1209 := by
  refine ⟨3, 2417, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2417)]
private theorem exists_1210 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1210 := by
  refine ⟨5, 2417, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2417)]
private theorem exists_1211 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1211 := by
  refine ⟨7, 2417, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2417)]
private theorem exists_1212 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1212 := by
  refine ⟨3, 2423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2423)]
private theorem exists_1213 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1213 := by
  refine ⟨5, 2423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2423)]
private theorem exists_1214 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1214 := by
  refine ⟨7, 2423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2423)]
private theorem exists_1215 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1215 := by
  refine ⟨43, 2389, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 43), Nat.totient_prime (by norm_num : Nat.Prime 2389)]
private theorem exists_1216 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1216 := by
  refine ⟨11, 2423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2423)]
private theorem exists_1217 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1217 := by
  refine ⟨13, 2423, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2423)]
private theorem exists_1218 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1218 := by
  refine ⟨61, 2377, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 61), Nat.totient_prime (by norm_num : Nat.Prime 2377)]
private theorem exists_1219 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1219 := by
  refine ⟨3, 2437, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2437)]
private theorem exists_1220 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1220 := by
  refine ⟨5, 2437, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2437)]
private theorem exists_1221 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1221 := by
  refine ⟨3, 2441, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2441)]
private theorem exists_1222 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1222 := by
  refine ⟨5, 2441, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2441)]
private theorem exists_1223 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1223 := by
  refine ⟨7, 2441, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2441)]
private theorem exists_1224 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1224 := by
  refine ⟨3, 2447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2447)]
private theorem exists_1225 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1225 := by
  refine ⟨5, 2447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2447)]
private theorem exists_1226 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1226 := by
  refine ⟨7, 2447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2447)]
private theorem exists_1227 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1227 := by
  refine ⟨19, 2437, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2437)]
private theorem exists_1228 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1228 := by
  refine ⟨11, 2447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2447)]
private theorem exists_1229 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1229 := by
  refine ⟨13, 2447, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2447)]
private theorem exists_1230 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1230 := by
  refine ⟨3, 2459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2459)]
private theorem exists_1231 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1231 := by
  refine ⟨5, 2459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2459)]
private theorem exists_1232 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1232 := by
  refine ⟨7, 2459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2459)]
private theorem exists_1233 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1233 := by
  refine ⟨31, 2437, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 2437)]
private theorem exists_1234 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1234 := by
  refine ⟨3, 2467, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2467)]
private theorem exists_1235 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1235 := by
  refine ⟨5, 2467, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2467)]
private theorem exists_1236 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1236 := by
  refine ⟨7, 2467, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2467)]
private theorem exists_1237 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1237 := by
  refine ⟨3, 2473, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2473)]
private theorem exists_1238 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1238 := by
  refine ⟨5, 2473, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2473)]
private theorem exists_1239 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1239 := by
  refine ⟨3, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1240 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1240 := by
  refine ⟨5, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1241 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1241 := by
  refine ⟨7, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1242 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1242 := by
  refine ⟨13, 2473, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2473)]
private theorem exists_1243 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1243 := by
  refine ⟨11, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1244 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1244 := by
  refine ⟨13, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1245 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1245 := by
  refine ⟨19, 2473, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2473)]
private theorem exists_1246 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1246 := by
  refine ⟨17, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1247 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1247 := by
  refine ⟨19, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1248 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1248 := by
  refine ⟨31, 2467, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 2467)]
private theorem exists_1249 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1249 := by
  refine ⟨23, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1250 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1250 := by
  refine ⟨29, 2473, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 2473)]
private theorem exists_1251 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1251 := by
  refine ⟨31, 2473, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 2473)]
private theorem exists_1252 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1252 := by
  refine ⟨3, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1253 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1253 := by
  refine ⟨5, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1254 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1254 := by
  refine ⟨7, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1255 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1255 := by
  refine ⟨53, 2459, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 53), Nat.totient_prime (by norm_num : Nat.Prime 2459)]
private theorem exists_1256 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1256 := by
  refine ⟨11, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1257 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1257 := by
  refine ⟨13, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1258 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1258 := by
  refine ⟨41, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 41), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1259 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1259 := by
  refine ⟨17, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1260 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1260 := by
  refine ⟨19, 2503, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2503)]
private theorem exists_1261 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1261 := by
  refine ⟨3, 2521, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2521)]
private theorem exists_1262 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1262 := by
  refine ⟨5, 2521, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2521)]
private theorem exists_1263 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1263 := by
  refine ⟨7, 2521, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2521)]
private theorem exists_1264 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1264 := by
  refine ⟨53, 2477, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 53), Nat.totient_prime (by norm_num : Nat.Prime 2477)]
private theorem exists_1265 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1265 := by
  refine ⟨11, 2521, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2521)]
private theorem exists_1266 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1266 := by
  refine ⟨3, 2531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2531)]
private theorem exists_1267 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1267 := by
  refine ⟨5, 2531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2531)]
private theorem exists_1268 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1268 := by
  refine ⟨7, 2531, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2531)]
private theorem exists_1269 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1269 := by
  refine ⟨19, 2521, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2521)]
private theorem exists_1270 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1270 := by
  refine ⟨3, 2539, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2539)]
private theorem exists_1271 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1271 := by
  refine ⟨5, 2539, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2539)]
private theorem exists_1272 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1272 := by
  refine ⟨3, 2543, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2543)]
private theorem exists_1273 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1273 := by
  refine ⟨5, 2543, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2543)]
private theorem exists_1274 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1274 := by
  refine ⟨7, 2543, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2543)]
private theorem exists_1275 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1275 := by
  refine ⟨3, 2549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2549)]
private theorem exists_1276 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1276 := by
  refine ⟨3, 2551, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2551)]
private theorem exists_1277 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1277 := by
  refine ⟨5, 2551, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2551)]
private theorem exists_1278 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1278 := by
  refine ⟨7, 2551, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2551)]
private theorem exists_1279 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1279 := by
  refine ⟨3, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1280 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1280 := by
  refine ⟨5, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1281 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1281 := by
  refine ⟨7, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1282 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1282 := by
  refine ⟨17, 2549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2549)]
private theorem exists_1283 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1283 := by
  refine ⟨11, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1284 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1284 := by
  refine ⟨13, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1285 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1285 := by
  refine ⟨23, 2549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2549)]
private theorem exists_1286 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1286 := by
  refine ⟨17, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1287 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1287 := by
  refine ⟨19, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 19), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1288 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1288 := by
  refine ⟨29, 2549, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 29), Nat.totient_prime (by norm_num : Nat.Prime 2549)]
private theorem exists_1289 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1289 := by
  refine ⟨23, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1290 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1290 := by
  refine ⟨3, 2579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2579)]
private theorem exists_1291 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1291 := by
  refine ⟨5, 2579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2579)]
private theorem exists_1292 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1292 := by
  refine ⟨7, 2579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2579)]
private theorem exists_1293 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1293 := by
  refine ⟨31, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1294 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1294 := by
  refine ⟨11, 2579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2579)]
private theorem exists_1295 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1295 := by
  refine ⟨13, 2579, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2579)]
private theorem exists_1296 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1296 := by
  refine ⟨3, 2591, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2591)]
private theorem exists_1297 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1297 := by
  refine ⟨3, 2593, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2593)]
private theorem exists_1298 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1298 := by
  refine ⟨5, 2593, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2593)]
private theorem exists_1299 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1299 := by
  refine ⟨7, 2593, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2593)]
private theorem exists_1300 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1300 := by
  refine ⟨11, 2591, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2591)]
private theorem exists_1301 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1301 := by
  refine ⟨11, 2593, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2593)]
private theorem exists_1302 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1302 := by
  refine ⟨13, 2593, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2593)]
private theorem exists_1303 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1303 := by
  refine ⟨17, 2591, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2591)]
private theorem exists_1304 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1304 := by
  refine ⟨17, 2593, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 17), Nat.totient_prime (by norm_num : Nat.Prime 2593)]
private theorem exists_1305 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1305 := by
  refine ⟨3, 2609, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2609)]
private theorem exists_1306 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1306 := by
  refine ⟨5, 2609, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2609)]
private theorem exists_1307 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1307 := by
  refine ⟨7, 2609, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2609)]
private theorem exists_1308 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1308 := by
  refine ⟨61, 2557, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 61), Nat.totient_prime (by norm_num : Nat.Prime 2557)]
private theorem exists_1309 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1309 := by
  refine ⟨3, 2617, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2617)]
private theorem exists_1310 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1310 := by
  refine ⟨5, 2617, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2617)]
private theorem exists_1311 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1311 := by
  refine ⟨3, 2621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2621)]
private theorem exists_1312 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1312 := by
  refine ⟨5, 2621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2621)]
private theorem exists_1313 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1313 := by
  refine ⟨7, 2621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2621)]
private theorem exists_1314 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1314 := by
  refine ⟨13, 2617, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2617)]
private theorem exists_1315 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1315 := by
  refine ⟨11, 2621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2621)]
private theorem exists_1316 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1316 := by
  refine ⟨13, 2621, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2621)]
private theorem exists_1317 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1317 := by
  refine ⟨3, 2633, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2633)]
private theorem exists_1318 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1318 := by
  refine ⟨5, 2633, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2633)]
private theorem exists_1319 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1319 := by
  refine ⟨7, 2633, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2633)]
private theorem exists_1320 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1320 := by
  refine ⟨103, 2539, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 103), Nat.totient_prime (by norm_num : Nat.Prime 2539)]
private theorem exists_1321 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1321 := by
  refine ⟨11, 2633, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2633)]
private theorem exists_1322 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1322 := by
  refine ⟨13, 2633, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2633)]
private theorem exists_1323 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1323 := by
  refine ⟨31, 2617, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 31), Nat.totient_prime (by norm_num : Nat.Prime 2617)]
private theorem exists_1324 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1324 := by
  refine ⟨3, 2647, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2647)]
private theorem exists_1325 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1325 := by
  refine ⟨5, 2647, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2647)]
private theorem exists_1326 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1326 := by
  refine ⟨7, 2647, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2647)]
private theorem exists_1327 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1327 := by
  refine ⟨23, 2633, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 23), Nat.totient_prime (by norm_num : Nat.Prime 2633)]
private theorem exists_1328 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1328 := by
  refine ⟨11, 2647, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 11), Nat.totient_prime (by norm_num : Nat.Prime 2647)]
private theorem exists_1329 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1329 := by
  refine ⟨3, 2657, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2657)]
private theorem exists_1330 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1330 := by
  refine ⟨3, 2659, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2659)]
private theorem exists_1331 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1331 := by
  refine ⟨5, 2659, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2659)]
private theorem exists_1332 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1332 := by
  refine ⟨3, 2663, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2663)]
private theorem exists_1333 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1333 := by
  refine ⟨5, 2663, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2663)]
private theorem exists_1334 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1334 := by
  refine ⟨7, 2663, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2663)]
private theorem exists_1335 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1335 := by
  refine ⟨13, 2659, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 13), Nat.totient_prime (by norm_num : Nat.Prime 2659)]
private theorem exists_1336 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1336 := by
  refine ⟨3, 2671, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2671)]
private theorem exists_1337 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1337 := by
  refine ⟨5, 2671, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2671)]
private theorem exists_1338 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1338 := by
  refine ⟨7, 2671, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2671)]
private theorem exists_1339 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1339 := by
  refine ⟨3, 2677, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2677)]
private theorem exists_1340 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1340 := by
  refine ⟨5, 2677, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2677)]
private theorem exists_1341 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1341 := by
  refine ⟨7, 2677, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2677)]
private theorem exists_1342 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1342 := by
  refine ⟨3, 2683, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2683)]
private theorem exists_1343 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1343 := by
  refine ⟨5, 2683, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2683)]
private theorem exists_1344 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1344 := by
  refine ⟨3, 2687, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2687)]
private theorem exists_1345 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1345 := by
  refine ⟨3, 2689, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2689)]
private theorem exists_1346 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1346 := by
  refine ⟨5, 2689, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2689)]
private theorem exists_1347 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1347 := by
  refine ⟨3, 2693, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2693)]
private theorem exists_1348 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1348 := by
  refine ⟨5, 2693, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 5), Nat.totient_prime (by norm_num : Nat.Prime 2693)]
private theorem exists_1349 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1349 := by
  refine ⟨7, 2693, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 7), Nat.totient_prime (by norm_num : Nat.Prime 2693)]
private theorem exists_1350 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 1350 := by
  refine ⟨3, 2699, by norm_num, by norm_num, (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by norm_num), ?_⟩
  rw [Nat.totient_prime (by norm_num : Nat.Prime 3), Nat.totient_prime (by norm_num : Nat.Prime 2699)]

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop := ∀ n : ℕ, 1350 < n → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

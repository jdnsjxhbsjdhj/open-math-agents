import OMAReductions.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a255472.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a255472

private theorem exists_1201 :
    3 < 1201 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1201 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2389, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1202 :
    3 < 1202 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1202 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2399, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1203 :
    3 < 1203 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1203 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2399, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1204 :
    3 < 1204 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1204 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2377, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1205 :
    3 < 1205 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1205 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2399, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1206 :
    3 < 1206 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1206 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2399, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1207 :
    3 < 1207 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1207 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2411, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1208 :
    3 < 1208 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1208 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2411, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1209 :
    3 < 1209 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1209 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2411, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1210 :
    3 < 1210 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1210 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2417, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1211 :
    3 < 1211 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1211 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2417, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1212 :
    3 < 1212 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1212 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2417, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1213 :
    3 < 1213 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1213 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2389, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1214 :
    3 < 1214 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1214 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2423, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1215 :
    3 < 1215 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1215 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2423, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1216 :
    3 < 1216 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1216 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2371, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1217 :
    3 < 1217 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1217 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2423, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1218 :
    3 < 1218 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1218 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2423, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1219 :
    3 < 1219 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1219 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2377, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1220 :
    3 < 1220 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1220 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2423, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1221 :
    3 < 1221 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1221 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2437, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1222 :
    3 < 1222 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1222 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2441, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1223 :
    3 < 1223 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1223 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2441, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1224 :
    3 < 1224 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1224 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2441, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1225 :
    3 < 1225 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1225 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2437, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1226 :
    3 < 1226 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1226 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2447, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1227 :
    3 < 1227 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1227 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2447, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1228 :
    3 < 1228 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1228 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨67, 2389, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1229 :
    3 < 1229 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1229 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2447, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1230 :
    3 < 1230 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1230 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2447, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1231 :
    3 < 1231 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1231 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨73, 2389, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1232 :
    3 < 1232 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1232 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2459, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1233 :
    3 < 1233 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1233 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2459, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1234 :
    3 < 1234 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1234 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2437, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1235 :
    3 < 1235 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1235 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2467, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1236 :
    3 < 1236 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1236 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2467, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1237 :
    3 < 1237 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1237 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2467, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1238 :
    3 < 1238 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1238 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2459, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1239 :
    3 < 1239 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1239 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2473, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1240 :
    3 < 1240 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1240 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2473, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1241 :
    3 < 1241 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1241 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1242 :
    3 < 1242 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1242 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1243 :
    3 < 1243 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1243 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2473, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1244 :
    3 < 1244 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1244 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1245 :
    3 < 1245 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1245 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1246 :
    3 < 1246 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1246 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨103, 2389, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1247 :
    3 < 1247 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1247 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1248 :
    3 < 1248 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1248 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2473, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1249 :
    3 < 1249 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1249 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2467, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1250 :
    3 < 1250 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1250 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1251 :
    3 < 1251 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1251 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2441, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1252 :
    3 < 1252 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1252 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2473, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1253 :
    3 < 1253 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1253 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨47, 2459, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1254 :
    3 < 1254 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1254 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2503, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1255 :
    3 < 1255 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1255 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2503, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1256 :
    3 < 1256 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1256 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨53, 2459, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1257 :
    3 < 1257 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1257 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2503, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1258 :
    3 < 1258 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1258 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2503, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1259 :
    3 < 1259 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1259 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨41, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1260 :
    3 < 1260 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1260 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2503, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1261 :
    3 < 1261 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1261 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨139, 2383, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1262 :
    3 < 1262 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1262 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨47, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1263 :
    3 < 1263 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1263 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2521, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1264 :
    3 < 1264 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1264 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2521, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1265 :
    3 < 1265 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1265 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨53, 2477, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1266 :
    3 < 1266 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1266 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2521, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1267 :
    3 < 1267 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1267 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2521, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1268 :
    3 < 1268 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1268 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2531, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1269 :
    3 < 1269 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1269 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2531, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1270 :
    3 < 1270 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1270 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2503, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1271 :
    3 < 1271 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1271 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2531, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1272 :
    3 < 1272 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1272 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2539, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1273 :
    3 < 1273 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1273 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2543, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1274 :
    3 < 1274 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1274 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2543, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1275 :
    3 < 1275 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1275 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2543, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1276 :
    3 < 1276 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1276 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2539, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1277 :
    3 < 1277 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1277 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2551, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1278 :
    3 < 1278 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1278 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2551, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1279 :
    3 < 1279 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1279 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2551, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1280 :
    3 < 1280 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1280 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2549, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1281 :
    3 < 1281 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1281 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1282 :
    3 < 1282 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1282 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1283 :
    3 < 1283 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1283 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2549, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1284 :
    3 < 1284 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1284 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1285 :
    3 < 1285 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1285 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1286 :
    3 < 1286 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1286 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2549, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1287 :
    3 < 1287 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1287 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1288 :
    3 < 1288 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1288 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2539, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1289 :
    3 < 1289 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1289 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨47, 2531, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1290 :
    3 < 1290 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1290 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1291 :
    3 < 1291 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1291 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2551, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1292 :
    3 < 1292 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1292 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2579, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1293 :
    3 < 1293 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1293 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2579, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1294 :
    3 < 1294 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1294 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1295 :
    3 < 1295 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1295 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2579, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1296 :
    3 < 1296 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1296 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2579, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1297 :
    3 < 1297 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1297 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨37, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1298 :
    3 < 1298 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1298 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2591, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1299 :
    3 < 1299 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1299 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2593, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1300 :
    3 < 1300 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1300 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2593, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1301 :
    3 < 1301 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1301 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2591, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1302 :
    3 < 1302 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1302 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2593, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1303 :
    3 < 1303 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1303 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2593, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1304 :
    3 < 1304 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1304 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2591, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1305 :
    3 < 1305 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1305 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2593, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1306 :
    3 < 1306 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1306 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2551, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1307 :
    3 < 1307 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1307 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2609, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1308 :
    3 < 1308 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1308 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2609, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1309 :
    3 < 1309 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1309 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨61, 2557, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1310 :
    3 < 1310 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1310 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2609, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1311 :
    3 < 1311 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1311 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1312 :
    3 < 1312 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1312 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1313 :
    3 < 1313 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1313 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2621, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1314 :
    3 < 1314 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1314 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2621, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1315 :
    3 < 1315 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1315 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1316 :
    3 < 1316 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1316 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2621, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1317 :
    3 < 1317 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1317 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2621, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1318 :
    3 < 1318 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1318 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨97, 2539, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1319 :
    3 < 1319 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1319 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2633, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1320 :
    3 < 1320 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1320 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2633, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1321 :
    3 < 1321 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1321 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨103, 2539, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1322 :
    3 < 1322 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1322 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2633, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1323 :
    3 < 1323 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1323 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2633, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1324 :
    3 < 1324 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1324 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨31, 2617, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1325 :
    3 < 1325 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1325 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨17, 2633, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1326 :
    3 < 1326 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1326 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2647, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1327 :
    3 < 1327 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1327 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2647, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1328 :
    3 < 1328 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1328 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨23, 2633, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1329 :
    3 < 1329 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1329 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨11, 2647, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1330 :
    3 < 1330 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1330 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2657, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1331 :
    3 < 1331 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1331 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2657, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1332 :
    3 < 1332 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1332 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2659, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1333 :
    3 < 1333 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1333 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2659, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1334 :
    3 < 1334 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1334 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2663, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1335 :
    3 < 1335 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1335 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2663, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1336 :
    3 < 1336 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1336 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨13, 2659, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1337 :
    3 < 1337 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1337 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2671, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1338 :
    3 < 1338 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1338 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2671, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1339 :
    3 < 1339 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1339 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2671, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1340 :
    3 < 1340 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1340 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1341 :
    3 < 1341 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1341 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1342 :
    3 < 1342 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1342 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2677, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1343 :
    3 < 1343 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1343 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2683, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1344 :
    3 < 1344 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1344 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2683, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1345 :
    3 < 1345 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1345 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2687, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1346 :
    3 < 1346 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1346 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2687, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1347 :
    3 < 1347 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1347 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2689, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1348 :
    3 < 1348 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1348 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨3, 2693, by norm_num, by norm_num, by norm_num, by norm_num, Or.inr ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1349 :
    3 < 1349 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1349 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨5, 2693, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩
private theorem exists_1350 :
    3 < 1350 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * 1350 ∧ (IsA023201 p ∨ IsA023201 q) :=
  fun h3 =>  ⟨7, 2693, by norm_num, by norm_num, by norm_num, by norm_num, Or.inl ⟨by norm_num, by norm_num⟩⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) :
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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
    3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q) := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

def H2 : Prop := ∀ n : ℕ, 1350 < n → 3 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p + q = 2 * n ∧ (IsA023201 p ∨ IsA023201 q)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a255472_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

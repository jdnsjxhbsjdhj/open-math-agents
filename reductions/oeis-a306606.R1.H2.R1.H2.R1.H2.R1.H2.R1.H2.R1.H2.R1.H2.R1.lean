import OMAReductions.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a306606

/-! Threshold split for H2 of oeis-a306606.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a306606

private theorem exists_1201 (h0 : 0 < 1201) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1201 : ℤ) :=
  ⟨2, 5, (-1 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1202 (h0 : 0 < 1202) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1202 : ℤ) :=
  ⟨3, 0, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1203 (h0 : 0 < 1203) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1203 : ℤ) :=
  ⟨1, 2, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1204 (h0 : 0 < 1204) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1204 : ℤ) :=
  ⟨13, 6, (3 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1205 (h0 : 0 < 1205) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1205 : ℤ) :=
  ⟨4, 5, (-4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1206 (h0 : 0 < 1206) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1206 : ℤ) :=
  ⟨2, 2, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1207 (h0 : 0 < 1207) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1207 : ℤ) :=
  ⟨9, 0, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1208 (h0 : 0 < 1208) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1208 : ℤ) :=
  ⟨7, 5, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1209 (h0 : 0 < 1209) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1209 : ℤ) :=
  ⟨4, 0, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1210 (h0 : 0 < 1210) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1210 : ℤ) :=
  ⟨4, 1, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1211 (h0 : 0 < 1211) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1211 : ℤ) :=
  ⟨3, 2, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1212 (h0 : 0 < 1212) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1212 : ℤ) :=
  ⟨8, 3, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1213 (h0 : 0 < 1213) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1213 : ℤ) :=
  ⟨1, 4, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1214 (h0 : 0 < 1214) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1214 : ℤ) :=
  ⟨1, 6, (4 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1215 (h0 : 0 < 1215) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1215 : ℤ) :=
  ⟨18, 6, (0 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1216 (h0 : 0 < 1216) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1216 : ℤ) :=
  ⟨1, 6, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1217 (h0 : 0 < 1217) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1217 : ℤ) :=
  ⟨1, 7, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1218 (h0 : 0 < 1218) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1218 : ℤ) :=
  ⟨4, 2, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1219 (h0 : 0 < 1219) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1219 : ℤ) :=
  ⟨1, 5, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1220 (h0 : 0 < 1220) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1220 : ℤ) :=
  ⟨2, 7, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1221 (h0 : 0 < 1221) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1221 : ℤ) :=
  ⟨3, 4, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1222 (h0 : 0 < 1222) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1222 : ℤ) :=
  ⟨2, 5, (2 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1223 (h0 : 0 < 1223) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1223 : ℤ) :=
  ⟨8, 5, (4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1224 (h0 : 0 < 1224) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1224 : ℤ) :=
  ⟨3, 6, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1225 (h0 : 0 < 1225) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1225 : ℤ) :=
  ⟨3, 7, (3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1226 (h0 : 0 < 1226) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1226 : ℤ) :=
  ⟨1, 0, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1227 (h0 : 0 < 1227) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1227 : ℤ) :=
  ⟨1, 1, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1228 (h0 : 0 < 1228) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1228 : ℤ) :=
  ⟨1, 0, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1229 (h0 : 0 < 1229) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1229 : ℤ) :=
  ⟨1, 1, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1230 (h0 : 0 < 1230) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1230 : ℤ) :=
  ⟨1, 3, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1231 (h0 : 0 < 1231) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1231 : ℤ) :=
  ⟨2, 0, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1232 (h0 : 0 < 1232) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1232 : ℤ) :=
  ⟨2, 1, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1233 (h0 : 0 < 1233) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1233 : ℤ) :=
  ⟨2, 3, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1234 (h0 : 0 < 1234) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1234 : ℤ) :=
  ⟨1, 0, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1235 (h0 : 0 < 1235) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1235 : ℤ) :=
  ⟨1, 1, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1236 (h0 : 0 < 1236) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1236 : ℤ) :=
  ⟨1, 7, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1237 (h0 : 0 < 1237) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1237 : ℤ) :=
  ⟨1, 2, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1238 (h0 : 0 < 1238) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1238 : ℤ) :=
  ⟨2, 1, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1239 (h0 : 0 < 1239) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1239 : ℤ) :=
  ⟨1, 7, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1240 (h0 : 0 < 1240) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1240 : ℤ) :=
  ⟨2, 2, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1241 (h0 : 0 < 1241) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1241 : ℤ) :=
  ⟨4, 0, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1242 (h0 : 0 < 1242) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1242 : ℤ) :=
  ⟨2, 7, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1243 (h0 : 0 < 1243) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1243 : ℤ) :=
  ⟨1, 2, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1244 (h0 : 0 < 1244) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1244 : ℤ) :=
  ⟨3, 7, (1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1245 (h0 : 0 < 1245) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1245 : ℤ) :=
  ⟨3, 2, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1246 (h0 : 0 < 1246) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1246 : ℤ) :=
  ⟨2, 2, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1247 (h0 : 0 < 1247) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1247 : ℤ) :=
  ⟨3, 7, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1248 (h0 : 0 < 1248) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1248 : ℤ) :=
  ⟨6, 4, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1249 (h0 : 0 < 1249) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1249 : ℤ) :=
  ⟨4, 0, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1250 (h0 : 0 < 1250) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1250 : ℤ) :=
  ⟨4, 1, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1251 (h0 : 0 < 1251) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1251 : ℤ) :=
  ⟨3, 2, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1252 (h0 : 0 < 1252) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1252 : ℤ) :=
  ⟨4, 2, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1253 (h0 : 0 < 1253) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1253 : ℤ) :=
  ⟨5, 1, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1254 (h0 : 0 < 1254) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1254 : ℤ) :=
  ⟨4, 7, (-1 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1255 (h0 : 0 < 1255) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1255 : ℤ) :=
  ⟨14, 7, (-3 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1256 (h0 : 0 < 1256) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1256 : ℤ) :=
  ⟨11, 2, (-4 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1257 (h0 : 0 < 1257) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1257 : ℤ) :=
  ⟨8, 0, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1258 (h0 : 0 < 1258) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1258 : ℤ) :=
  ⟨4, 2, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1259 (h0 : 0 < 1259) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1259 : ℤ) :=
  ⟨5, 1, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1260 (h0 : 0 < 1260) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1260 : ℤ) :=
  ⟨1, 7, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1261 (h0 : 0 < 1261) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1261 : ℤ) :=
  ⟨5, 2, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1262 (h0 : 0 < 1262) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1262 : ℤ) :=
  ⟨1, 3, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1263 (h0 : 0 < 1263) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1263 : ℤ) :=
  ⟨2, 7, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1264 (h0 : 0 < 1264) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1264 : ℤ) :=
  ⟨1, 3, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1265 (h0 : 0 < 1265) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1265 : ℤ) :=
  ⟨2, 3, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1266 (h0 : 0 < 1266) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1266 : ℤ) :=
  ⟨8, 2, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1267 (h0 : 0 < 1267) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1267 : ℤ) :=
  ⟨2, 3, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1268 (h0 : 0 < 1268) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1268 : ℤ) :=
  ⟨3, 7, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1269 (h0 : 0 < 1269) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1269 : ℤ) :=
  ⟨1, 7, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1270 (h0 : 0 < 1270) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1270 : ℤ) :=
  ⟨1, 3, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1271 (h0 : 0 < 1271) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1271 : ℤ) :=
  ⟨1, 7, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1272 (h0 : 0 < 1272) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1272 : ℤ) :=
  ⟨2, 7, (4 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1273 (h0 : 0 < 1273) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1273 : ℤ) :=
  ⟨2, 3, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1274 (h0 : 0 < 1274) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1274 : ℤ) :=
  ⟨2, 7, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1275 (h0 : 0 < 1275) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1275 : ℤ) :=
  ⟨4, 7, (2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1276 (h0 : 0 < 1276) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1276 : ℤ) :=
  ⟨1, 0, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1277 (h0 : 0 < 1277) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1277 : ℤ) :=
  ⟨1, 1, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1278 (h0 : 0 < 1278) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1278 : ℤ) :=
  ⟨3, 3, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1279 (h0 : 0 < 1279) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1279 : ℤ) :=
  ⟨2, 0, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1280 (h0 : 0 < 1280) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1280 : ℤ) :=
  ⟨2, 1, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1281 (h0 : 0 < 1281) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1281 : ℤ) :=
  ⟨13, 0, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1282 (h0 : 0 < 1282) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1282 : ℤ) :=
  ⟨7, 0, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1283 (h0 : 0 < 1283) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1283 : ℤ) :=
  ⟨7, 1, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1284 (h0 : 0 < 1284) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1284 : ℤ) :=
  ⟨1, 7, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1285 (h0 : 0 < 1285) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1285 : ℤ) :=
  ⟨1, 2, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1286 (h0 : 0 < 1286) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1286 : ℤ) :=
  ⟨4, 7, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1287 (h0 : 0 < 1287) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1287 : ℤ) :=
  ⟨2, 7, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1288 (h0 : 0 < 1288) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1288 : ℤ) :=
  ⟨2, 2, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1289 (h0 : 0 < 1289) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1289 : ℤ) :=
  ⟨8, 0, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1290 (h0 : 0 < 1290) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1290 : ℤ) :=
  ⟨8, 1, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1291 (h0 : 0 < 1291) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1291 : ℤ) :=
  ⟨4, 0, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1292 (h0 : 0 < 1292) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1292 : ℤ) :=
  ⟨3, 7, (-2 : ℤ), (-3 : ℤ), by norm_num, by decide⟩
private theorem exists_1293 (h0 : 0 < 1293) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1293 : ℤ) :=
  ⟨3, 2, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1294 (h0 : 0 < 1294) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1294 : ℤ) :=
  ⟨1, 4, (-3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1295 (h0 : 0 < 1295) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1295 : ℤ) :=
  ⟨5, 7, (4 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1296 (h0 : 0 < 1296) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1296 : ℤ) :=
  ⟨9, 6, (-4 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1297 (h0 : 0 < 1297) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1297 : ℤ) :=
  ⟨1, 8, (0 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1298 (h0 : 0 < 1298) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1298 : ℤ) :=
  ⟨1, 7, (-3 : ℤ), (3 : ℤ), by norm_num, by decide⟩
private theorem exists_1299 (h0 : 0 < 1299) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1299 : ℤ) :=
  ⟨1, 8, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1300 (h0 : 0 < 1300) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1300 : ℤ) :=
  ⟨1, 8, (1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1301 (h0 : 0 < 1301) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1301 : ℤ) :=
  ⟨1, 8, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1302 (h0 : 0 < 1302) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1302 : ℤ) :=
  ⟨2, 8, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1303 (h0 : 0 < 1303) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1303 : ℤ) :=
  ⟨1, 8, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1304 (h0 : 0 < 1304) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1304 : ℤ) :=
  ⟨2, 8, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1305 (h0 : 0 < 1305) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1305 : ℤ) :=
  ⟨1, 8, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1306 (h0 : 0 < 1306) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1306 : ℤ) :=
  ⟨1, 8, (1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1307 (h0 : 0 < 1307) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1307 : ℤ) :=
  ⟨3, 8, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1308 (h0 : 0 < 1308) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1308 : ℤ) :=
  ⟨2, 8, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1309 (h0 : 0 < 1309) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1309 : ℤ) :=
  ⟨1, 8, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1310 (h0 : 0 < 1310) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1310 : ℤ) :=
  ⟨7, 3, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1311 (h0 : 0 < 1311) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1311 : ℤ) :=
  ⟨3, 8, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1312 (h0 : 0 < 1312) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1312 : ℤ) :=
  ⟨1, 3, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1313 (h0 : 0 < 1313) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1313 : ℤ) :=
  ⟨3, 8, (0 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1314 (h0 : 0 < 1314) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1314 : ℤ) :=
  ⟨3, 8, (1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1315 (h0 : 0 < 1315) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1315 : ℤ) :=
  ⟨2, 3, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1316 (h0 : 0 < 1316) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1316 : ℤ) :=
  ⟨4, 8, (-1 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1317 (h0 : 0 < 1317) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1317 : ℤ) :=
  ⟨3, 8, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1318 (h0 : 0 < 1318) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1318 : ℤ) :=
  ⟨4, 8, (-1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1319 (h0 : 0 < 1319) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1319 : ℤ) :=
  ⟨1, 7, (4 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1320 (h0 : 0 < 1320) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1320 : ℤ) :=
  ⟨3, 3, (5 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1321 (h0 : 0 < 1321) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1321 : ℤ) :=
  ⟨4, 8, (1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1322 (h0 : 0 < 1322) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1322 : ℤ) :=
  ⟨1, 8, (2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1323 (h0 : 0 < 1323) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1323 : ℤ) :=
  ⟨5, 8, (0 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1324 (h0 : 0 < 1324) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1324 : ℤ) :=
  ⟨1, 0, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1325 (h0 : 0 < 1325) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1325 : ℤ) :=
  ⟨1, 1, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1326 (h0 : 0 < 1326) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1326 : ℤ) :=
  ⟨1, 4, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1327 (h0 : 0 < 1327) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1327 : ℤ) :=
  ⟨2, 0, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1328 (h0 : 0 < 1328) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1328 : ℤ) :=
  ⟨1, 4, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1329 (h0 : 0 < 1329) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1329 : ℤ) :=
  ⟨2, 4, (5 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1330 (h0 : 0 < 1330) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1330 : ℤ) :=
  ⟨1, 8, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1331 (h0 : 0 < 1331) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1331 : ℤ) :=
  ⟨2, 4, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1332 (h0 : 0 < 1332) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1332 : ℤ) :=
  ⟨3, 0, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1333 (h0 : 0 < 1333) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1333 : ℤ) :=
  ⟨1, 2, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1334 (h0 : 0 < 1334) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1334 : ℤ) :=
  ⟨1, 4, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1335 (h0 : 0 < 1335) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1335 : ℤ) :=
  ⟨6, 8, (1 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1336 (h0 : 0 < 1336) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1336 : ℤ) :=
  ⟨2, 2, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1337 (h0 : 0 < 1337) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1337 : ℤ) :=
  ⟨2, 4, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1338 (h0 : 0 < 1338) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1338 : ℤ) :=
  ⟨1, 5, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1339 (h0 : 0 < 1339) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1339 : ℤ) :=
  ⟨4, 0, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1340 (h0 : 0 < 1340) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1340 : ℤ) :=
  ⟨4, 1, (5 : ℤ), (-2 : ℤ), by norm_num, by decide⟩
private theorem exists_1341 (h0 : 0 < 1341) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1341 : ℤ) :=
  ⟨2, 5, (3 : ℤ), (4 : ℤ), by norm_num, by decide⟩
private theorem exists_1342 (h0 : 0 < 1342) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1342 : ℤ) :=
  ⟨3, 4, (5 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1343 (h0 : 0 < 1343) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1343 : ℤ) :=
  ⟨4, 4, (5 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1344 (h0 : 0 < 1344) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1344 : ℤ) :=
  ⟨6, 8, (-1 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1345 (h0 : 0 < 1345) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1345 : ℤ) :=
  ⟨4, 8, (2 : ℤ), (-1 : ℤ), by norm_num, by decide⟩
private theorem exists_1346 (h0 : 0 < 1346) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1346 : ℤ) :=
  ⟨1, 8, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1347 (h0 : 0 < 1347) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1347 : ℤ) :=
  ⟨1, 8, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩
private theorem exists_1348 (h0 : 0 < 1348) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1348 : ℤ) :=
  ⟨1, 8, (-2 : ℤ), (1 : ℤ), by norm_num, by decide⟩
private theorem exists_1349 (h0 : 0 < 1349) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1349 : ℤ) :=
  ⟨2, 8, (-2 : ℤ), (0 : ℤ), by norm_num, by decide⟩
private theorem exists_1350 (h0 : 0 < 1350) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (1350 : ℤ) :=
  ⟨2, 8, (0 : ℤ), (2 : ℤ), by norm_num, by decide⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : 0 < n) :
    ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

def H2 : Prop := ∀ n : ℕ, 1350 < n → 0 < n → ∃ w x : ℕ, ∃ y z : ℤ, 0 < w ∧
    (w : ℤ) ^ 2 + T (x : ℤ) ^ 2 + Pen y ^ 2 + 2 * Pen z ^ 2 = (n : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a306606_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

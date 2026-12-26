import OMAReductions.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a228428.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a228428

private theorem exists_1201 (h1 : 1 < 1201) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1201 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1197, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1197 = 70150771 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1202 (h1 : 1 < 1202) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1202 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1199, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1199 = 70385191 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1203 (h1 : 1 < 1203) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1203 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1198, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1198 = 70268467 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1204 (h1 : 1 < 1204) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1204 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨26, 1178, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 26 + polygonal 100 1178 = 67971523 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1205 (h1 : 1 < 1205) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1205 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1204, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1204 = 70973393 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1206 (h1 : 1 < 1206) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1206 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1187, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1187 = 68999111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1207 (h1 : 1 < 1207) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1207 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1179, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1179 = 68092111 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1208 (h1 : 1 < 1208) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1208 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1202, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1202 = 70739161 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1209 (h1 : 1 < 1209) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1209 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1193, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1193 = 69693593 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1210 (h1 : 1 < 1210) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1210 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1204, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1204 = 70974853 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1211 (h1 : 1 < 1211) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1211 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1207, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1207 = 71328251 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1212 (h1 : 1 < 1212) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1212 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1181, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1181 = 68331737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1213 (h1 : 1 < 1213) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1213 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1209, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1209 = 71564923 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1214 (h1 : 1 < 1214) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1214 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1199, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1199 = 70395097 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1215 (h1 : 1 < 1215) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1215 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1211, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1211 = 71801987 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1216 (h1 : 1 < 1216) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1216 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨30, 1186, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 30 + polygonal 100 1186 = 68908501 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1217 (h1 : 1 < 1217) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1217 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1196, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1196 = 70053367 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1218 (h1 : 1 < 1218) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1218 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1184, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1184 = 68688563 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1219 (h1 : 1 < 1219) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1219 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 1190, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 1190 = 69371191 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1220 (h1 : 1 < 1220) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1220 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1214, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1214 = 72159193 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1221 (h1 : 1 < 1221) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1221 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1220, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1220 = 72873041 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1222 (h1 : 1 < 1222) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1222 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1220, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1220 = 72873139 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1223 (h1 : 1 < 1223) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1223 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1219, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1219 = 72754163 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1224 (h1 : 1 < 1224) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1224 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1210, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1210 = 71691661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1225 (h1 : 1 < 1225) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1225 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1221, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1221 = 72993187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1226 (h1 : 1 < 1226) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1226 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨43, 1183, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 43 + polygonal 100 1183 = 68605811 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1227 (h1 : 1 < 1227) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1227 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1223, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1223 = 73232603 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1228 (h1 : 1 < 1228) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1228 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1222, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1222 = 73113721 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1229 (h1 : 1 < 1229) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1229 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1217, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1217 = 72521359 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1230 (h1 : 1 < 1230) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1230 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1228, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1228 = 73832371 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1231 (h1 : 1 < 1231) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1231 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1230, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1230 = 74073061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1232 (h1 : 1 < 1232) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1232 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1229, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1229 = 73952911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1233 (h1 : 1 < 1233) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1233 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1229, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1229 = 73953203 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1234 (h1 : 1 < 1234) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1234 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1224, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1224 = 73356247 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1235 (h1 : 1 < 1235) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1235 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1198, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1198 = 70332131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1236 (h1 : 1 < 1236) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1236 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1234, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1234 = 74555911 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1237 (h1 : 1 < 1237) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1237 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1236, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1236 = 74797777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1238 (h1 : 1 < 1238) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1238 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1223, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1223 = 73242217 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1239 (h1 : 1 < 1239) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1239 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1234, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1234 = 74556787 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1240 (h1 : 1 < 1240) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1240 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1229, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1229 = 73957963 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1241 (h1 : 1 < 1241) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1241 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1237, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1237 = 74919491 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1242 (h1 : 1 < 1242) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1242 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1228, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1228 = 73841113 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1243 (h1 : 1 < 1243) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1243 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1242, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1242 = 75526021 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1244 (h1 : 1 < 1244) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1244 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1229, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1229 = 73962817 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1245 (h1 : 1 < 1245) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1245 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1244, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1244 = 75769553 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1246 (h1 : 1 < 1246) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1246 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1228, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1228 = 73847131 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1247 (h1 : 1 < 1247) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1247 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1243, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1243 = 75648323 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1248 (h1 : 1 < 1248) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1248 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨43, 1205, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 43 + polygonal 100 1205 = 71179019 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1249 (h1 : 1 < 1249) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1249 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1245, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1245 = 75892051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1250 (h1 : 1 < 1250) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1250 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1244, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1244 = 75771013 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1251 (h1 : 1 < 1251) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1251 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1243, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1243 = 75650461 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1252 (h1 : 1 < 1252) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1252 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1250, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1250 = 76502599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1253 (h1 : 1 < 1253) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1253 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 1229, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 1229 = 73979413 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1254 (h1 : 1 < 1254) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1254 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1247, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1247 = 76137629 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1255 (h1 : 1 < 1255) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1255 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1254, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1254 = 76993093 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1256 (h1 : 1 < 1256) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1256 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1234, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1234 = 74578241 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1257 (h1 : 1 < 1257) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1257 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1253, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1253 = 76870883 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1258 (h1 : 1 < 1258) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1258 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨35, 1223, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 35 + polygonal 100 1223 = 73289767 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1259 (h1 : 1 < 1259) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1259 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1258, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1258 = 77485253 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1260 (h1 : 1 < 1260) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1260 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1258, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1258 = 77485351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1261 (h1 : 1 < 1261) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1261 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 1237, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 1237 = 74945701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1262 (h1 : 1 < 1262) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1262 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨27, 1235, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 27 + polygonal 100 1235 = 74710819 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1263 (h1 : 1 < 1263) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1263 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨20, 1243, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 20 + polygonal 100 1243 = 75666187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1264 (h1 : 1 < 1264) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1264 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1249, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1249 = 76390297 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1265 (h1 : 1 < 1265) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1265 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1264 = 78226433 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1266 (h1 : 1 < 1266) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1266 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1232, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1232 = 74368691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1267 (h1 : 1 < 1267) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1267 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨37, 1230, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 37 + polygonal 100 1230 = 74137699 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1268 (h1 : 1 < 1268) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1268 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1265, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1265 = 78350599 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1269 (h1 : 1 < 1269) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1269 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1265, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1265 = 78350891 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1270 (h1 : 1 < 1270) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1270 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1264 = 78227893 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1271 (h1 : 1 < 1271) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1271 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1270, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1270 = 78971141 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1272 (h1 : 1 < 1272) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1272 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1265, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1265 = 78352349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1273 (h1 : 1 < 1273) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1273 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1264 = 78229933 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1274 (h1 : 1 < 1274) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1274 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1264 = 78230807 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1275 (h1 : 1 < 1275) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1275 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1274, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1274 = 79469573 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1276 (h1 : 1 < 1276) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1276 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1274, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1274 = 79469671 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1277 (h1 : 1 < 1277) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1277 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨36, 1241, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 36 + polygonal 100 1241 = 75465547 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1278 (h1 : 1 < 1278) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1278 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1259, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1259 = 77625143 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1279 (h1 : 1 < 1279) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1279 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1278, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1278 = 79969573 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1280 (h1 : 1 < 1280) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1280 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1277, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1277 = 79844719 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1281 (h1 : 1 < 1281) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1281 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨17, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 17 + polygonal 100 1264 = 78239641 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1282 (h1 : 1 < 1282) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1282 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1260, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1260 = 77754349 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1283 (h1 : 1 < 1283) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1283 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1279, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1279 = 80095403 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1284 (h1 : 1 < 1284) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1284 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1262, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1262 = 78001409 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1285 (h1 : 1 < 1285) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1285 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1284, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1284 = 80722513 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1286 (h1 : 1 < 1286) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1286 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1283, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1283 = 80597071 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1287 (h1 : 1 < 1287) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1287 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1286, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1286 = 80974277 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1288 (h1 : 1 < 1288) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1288 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1285, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1285 = 80848639 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1289 (h1 : 1 < 1289) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1289 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1264 = 78255557 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1290 (h1 : 1 < 1290) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1290 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1288, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1288 = 81226531 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1291 (h1 : 1 < 1291) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1291 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨28, 1263, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 28 + polygonal 100 1263 = 78139351 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1292 (h1 : 1 < 1292) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1292 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1286, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1286 = 80975737 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1293 (h1 : 1 < 1293) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1293 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1289, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1289 = 81353243 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1294 (h1 : 1 < 1294) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1294 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1272, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1272 = 79242589 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1295 (h1 : 1 < 1295) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1295 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨93, 1202, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 93 + polygonal 100 1202 = 71152759 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1296 (h1 : 1 < 1296) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1296 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1285, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1285 = 80853691 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1297 (h1 : 1 < 1297) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1297 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1293, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1293 = 81859123 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1298 (h1 : 1 < 1298) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1298 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨58, 1240, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 58 + polygonal 100 1240 = 75443279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1299 (h1 : 1 < 1299) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1299 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨16, 1283, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 16 + polygonal 100 1283 = 80608433 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1300 (h1 : 1 < 1300) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1300 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1297, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1297 = 82366279 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1301 (h1 : 1 < 1301) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1301 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1300, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1300 = 82747601 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1302 (h1 : 1 < 1302) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1302 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨38, 1264, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 38 + polygonal 100 1264 = 78294661 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1303 (h1 : 1 < 1303) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1303 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1299, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1299 = 82620883 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1304 (h1 : 1 < 1304) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1304 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1285, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1285 = 80864951 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1305 (h1 : 1 < 1305) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1305 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1297, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1297 = 82368709 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1306 (h1 : 1 < 1306) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1306 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1300, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1300 = 82749061 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1307 (h1 : 1 < 1307) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1307 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1303, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1303 = 83130683 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1308 (h1 : 1 < 1308) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1308 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨34, 1274, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 34 + polygonal 100 1274 = 79524023 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1309 (h1 : 1 < 1309) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1309 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨32, 1277, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 32 + polygonal 100 1277 = 79892569 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1310 (h1 : 1 < 1310) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1310 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨18, 1292, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 18 + polygonal 100 1292 = 81746779 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1311 (h1 : 1 < 1311) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1311 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨5, 1306, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 5 + polygonal 100 1306 = 83514451 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1312 (h1 : 1 < 1312) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1312 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨2, 1310, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 2 + polygonal 100 1310 = 84026119 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1313 (h1 : 1 < 1313) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1313 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨24, 1289, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 24 + polygonal 100 1289 = 81379453 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1314 (h1 : 1 < 1314) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1314 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1304, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1304 = 83262167 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1315 (h1 : 1 < 1315) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1315 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨13, 1302, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 13 + polygonal 100 1302 = 83010079 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1316 (h1 : 1 < 1316) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1316 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1313, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1313 = 84411751 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1317 (h1 : 1 < 1317) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1317 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1316, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1316 = 84797777 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1318 (h1 : 1 < 1318) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1318 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1315, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1315 = 84669199 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1319 (h1 : 1 < 1319) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1319 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1294, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1294 = 82014377 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1320 (h1 : 1 < 1320) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1320 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1301, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1301 = 82891607 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1321 (h1 : 1 < 1321) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1321 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1317, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1317 = 84927331 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1322 (h1 : 1 < 1322) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1322 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨3, 1319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 3 + polygonal 100 1319 = 85185271 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1323 (h1 : 1 < 1323) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1323 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨68, 1255, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 68 + polygonal 100 1255 = 77337019 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1324 (h1 : 1 < 1324) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1324 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1314, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1314 = 84544507 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1325 (h1 : 1 < 1325) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1325 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1321, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1321 = 85444187 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1326 (h1 : 1 < 1326) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1326 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1319 = 85187021 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1327 (h1 : 1 < 1327) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1327 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1319 = 85187701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1328 (h1 : 1 < 1328) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1328 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨15, 1313, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 15 + polygonal 100 1313 = 84421657 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1329 (h1 : 1 < 1329) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1329 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨29, 1300, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 29 + polygonal 100 1300 = 82787011 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1330 (h1 : 1 < 1330) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1330 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨6, 1324, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 6 + polygonal 100 1324 = 85833733 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1331 (h1 : 1 < 1331) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1331 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1310, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1310 = 84046411 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1332 (h1 : 1 < 1332) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1332 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1310, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1310 = 84048449 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1333 (h1 : 1 < 1333) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1333 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨25, 1308, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 25 + polygonal 100 1308 = 83798677 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1334 (h1 : 1 < 1334) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1334 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨19, 1315, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 19 + polygonal 100 1315 = 84685511 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1335 (h1 : 1 < 1335) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1335 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨8, 1327, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 8 + polygonal 100 1327 = 86224549 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1336 (h1 : 1 < 1336) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1336 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1322, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1322 = 85581901 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1337 (h1 : 1 < 1337) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1337 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨4, 1333, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 4 + polygonal 100 1333 = 87004163 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1338 (h1 : 1 < 1338) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1338 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1328, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1328 = 86356247 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1339 (h1 : 1 < 1339) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1339 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨9, 1330, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 9 + polygonal 100 1330 = 86615761 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1340 (h1 : 1 < 1340) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1340 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨7, 1333, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 7 + polygonal 100 1333 = 87005621 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1341 (h1 : 1 < 1341) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1341 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨80, 1261, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 80 + polygonal 100 1261 = 78162001 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1342 (h1 : 1 < 1342) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1342 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨14, 1328, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 14 + polygonal 100 1328 = 86360713 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1343 (h1 : 1 < 1343) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1343 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1342, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1342 = 88182821 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1344 (h1 : 1 < 1344) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1344 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨10, 1334, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 10 + polygonal 100 1334 = 87138587 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1345 (h1 : 1 < 1345) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1345 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨12, 1333, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 12 + polygonal 100 1333 = 87009991 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1346 (h1 : 1 < 1346) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1346 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨22, 1324, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 22 + polygonal 100 1324 = 85854701 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1347 (h1 : 1 < 1347) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1347 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨1, 1346, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 1 + polygonal 100 1346 = 88709477 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1348 (h1 : 1 < 1348) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1348 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨11, 1337, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 11 + polygonal 100 1337 = 87532051 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1349 (h1 : 1 < 1349) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1349 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨21, 1328, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 21 + polygonal 100 1328 = 86372263 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num
private theorem exists_1350 (h1 : 1 < 1350) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ 1350 = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
  refine ⟨31, 1319, by decide, by decide, by decide, ?_⟩
  have hv : polygonal 99 31 + polygonal 100 1319 = 85230113 := by
    unfold polygonal
    decide
  rw [hv]
  norm_num

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 1 < n) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

def H2 : Prop := ∀ n : ℕ, 1350 < n → 1 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ (polygonal 99 x + polygonal 100 y).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a228428_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

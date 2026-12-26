import OMAReductions.R_oeis_a271778_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 (ho : 1201 % 4 = 2) :
    ∃ x y z w : ℕ, 1201 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1202 (ho : 1202 % 4 = 2) :
    ∃ x y z w : ℕ, 1202 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 2, 30, 17, by norm_num, ⟨47, by norm_num⟩⟩
private theorem exists_1203 (ho : 1203 % 4 = 2) :
    ∃ x y z w : ℕ, 1203 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1204 (ho : 1204 % 4 = 2) :
    ∃ x y z w : ℕ, 1204 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1205 (ho : 1205 % 4 = 2) :
    ∃ x y z w : ℕ, 1205 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1206 (ho : 1206 % 4 = 2) :
    ∃ x y z w : ℕ, 1206 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 27, 21, by norm_num, ⟨15, by norm_num⟩⟩
private theorem exists_1207 (ho : 1207 % 4 = 2) :
    ∃ x y z w : ℕ, 1207 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1208 (ho : 1208 % 4 = 2) :
    ∃ x y z w : ℕ, 1208 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1209 (ho : 1209 % 4 = 2) :
    ∃ x y z w : ℕ, 1209 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1210 (ho : 1210 % 4 = 2) :
    ∃ x y z w : ℕ, 1210 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 8, 28, 19, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_1211 (ho : 1211 % 4 = 2) :
    ∃ x y z w : ℕ, 1211 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1212 (ho : 1212 % 4 = 2) :
    ∃ x y z w : ℕ, 1212 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1213 (ho : 1213 % 4 = 2) :
    ∃ x y z w : ℕ, 1213 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1214 (ho : 1214 % 4 = 2) :
    ∃ x y z w : ℕ, 1214 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 33, 11, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1215 (ho : 1215 % 4 = 2) :
    ∃ x y z w : ℕ, 1215 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1216 (ho : 1216 % 4 = 2) :
    ∃ x y z w : ℕ, 1216 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1217 (ho : 1217 % 4 = 2) :
    ∃ x y z w : ℕ, 1217 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1218 (ho : 1218 % 4 = 2) :
    ∃ x y z w : ℕ, 1218 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 7, 29, 18, by norm_num, ⟨42, by norm_num⟩⟩
private theorem exists_1219 (ho : 1219 % 4 = 2) :
    ∃ x y z w : ℕ, 1219 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1220 (ho : 1220 % 4 = 2) :
    ∃ x y z w : ℕ, 1220 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1221 (ho : 1221 % 4 = 2) :
    ∃ x y z w : ℕ, 1221 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1222 (ho : 1222 % 4 = 2) :
    ∃ x y z w : ℕ, 1222 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 29, 19, by norm_num, ⟨37, by norm_num⟩⟩
private theorem exists_1223 (ho : 1223 % 4 = 2) :
    ∃ x y z w : ℕ, 1223 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1224 (ho : 1224 % 4 = 2) :
    ∃ x y z w : ℕ, 1224 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1225 (ho : 1225 % 4 = 2) :
    ∃ x y z w : ℕ, 1225 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1226 (ho : 1226 % 4 = 2) :
    ∃ x y z w : ℕ, 1226 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 18, 15, by norm_num, ⟨43, by norm_num⟩⟩
private theorem exists_1227 (ho : 1227 % 4 = 2) :
    ∃ x y z w : ℕ, 1227 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1228 (ho : 1228 % 4 = 2) :
    ∃ x y z w : ℕ, 1228 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1229 (ho : 1229 % 4 = 2) :
    ∃ x y z w : ℕ, 1229 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1230 (ho : 1230 % 4 = 2) :
    ∃ x y z w : ℕ, 1230 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 17, 19, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_1231 (ho : 1231 % 4 = 2) :
    ∃ x y z w : ℕ, 1231 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1232 (ho : 1232 % 4 = 2) :
    ∃ x y z w : ℕ, 1232 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1233 (ho : 1233 % 4 = 2) :
    ∃ x y z w : ℕ, 1233 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1234 (ho : 1234 % 4 = 2) :
    ∃ x y z w : ℕ, 1234 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 30, 18, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1235 (ho : 1235 % 4 = 2) :
    ∃ x y z w : ℕ, 1235 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1236 (ho : 1236 % 4 = 2) :
    ∃ x y z w : ℕ, 1236 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1237 (ho : 1237 % 4 = 2) :
    ∃ x y z w : ℕ, 1237 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1238 (ho : 1238 % 4 = 2) :
    ∃ x y z w : ℕ, 1238 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 28, 15, 15, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1239 (ho : 1239 % 4 = 2) :
    ∃ x y z w : ℕ, 1239 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1240 (ho : 1240 % 4 = 2) :
    ∃ x y z w : ℕ, 1240 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1241 (ho : 1241 % 4 = 2) :
    ∃ x y z w : ℕ, 1241 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1242 (ho : 1242 % 4 = 2) :
    ∃ x y z w : ℕ, 1242 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 4, 28, 21, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1243 (ho : 1243 % 4 = 2) :
    ∃ x y z w : ℕ, 1243 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1244 (ho : 1244 % 4 = 2) :
    ∃ x y z w : ℕ, 1244 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1245 (ho : 1245 % 4 = 2) :
    ∃ x y z w : ℕ, 1245 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1246 (ho : 1246 % 4 = 2) :
    ∃ x y z w : ℕ, 1246 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 9, 30, 16, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_1247 (ho : 1247 % 4 = 2) :
    ∃ x y z w : ℕ, 1247 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1248 (ho : 1248 % 4 = 2) :
    ∃ x y z w : ℕ, 1248 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1249 (ho : 1249 % 4 = 2) :
    ∃ x y z w : ℕ, 1249 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1250 (ho : 1250 % 4 = 2) :
    ∃ x y z w : ℕ, 1250 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 14, 18, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_1251 (ho : 1251 % 4 = 2) :
    ∃ x y z w : ℕ, 1251 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1252 (ho : 1252 % 4 = 2) :
    ∃ x y z w : ℕ, 1252 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1253 (ho : 1253 % 4 = 2) :
    ∃ x y z w : ℕ, 1253 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1254 (ho : 1254 % 4 = 2) :
    ∃ x y z w : ℕ, 1254 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 0, 35, 5, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_1255 (ho : 1255 % 4 = 2) :
    ∃ x y z w : ℕ, 1255 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1256 (ho : 1256 % 4 = 2) :
    ∃ x y z w : ℕ, 1256 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1257 (ho : 1257 % 4 = 2) :
    ∃ x y z w : ℕ, 1257 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1258 (ho : 1258 % 4 = 2) :
    ∃ x y z w : ℕ, 1258 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 1, 29, 20, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_1259 (ho : 1259 % 4 = 2) :
    ∃ x y z w : ℕ, 1259 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1260 (ho : 1260 % 4 = 2) :
    ∃ x y z w : ℕ, 1260 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1261 (ho : 1261 % 4 = 2) :
    ∃ x y z w : ℕ, 1261 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1262 (ho : 1262 % 4 = 2) :
    ∃ x y z w : ℕ, 1262 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 23, 18, 20, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_1263 (ho : 1263 % 4 = 2) :
    ∃ x y z w : ℕ, 1263 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1264 (ho : 1264 % 4 = 2) :
    ∃ x y z w : ℕ, 1264 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1265 (ho : 1265 % 4 = 2) :
    ∃ x y z w : ℕ, 1265 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1266 (ho : 1266 % 4 = 2) :
    ∃ x y z w : ℕ, 1266 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 8, 32, 13, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1267 (ho : 1267 % 4 = 2) :
    ∃ x y z w : ℕ, 1267 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1268 (ho : 1268 % 4 = 2) :
    ∃ x y z w : ℕ, 1268 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1269 (ho : 1269 % 4 = 2) :
    ∃ x y z w : ℕ, 1269 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1270 (ho : 1270 % 4 = 2) :
    ∃ x y z w : ℕ, 1270 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 12, 27, 19, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_1271 (ho : 1271 % 4 = 2) :
    ∃ x y z w : ℕ, 1271 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1272 (ho : 1272 % 4 = 2) :
    ∃ x y z w : ℕ, 1272 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1273 (ho : 1273 % 4 = 2) :
    ∃ x y z w : ℕ, 1273 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1274 (ho : 1274 % 4 = 2) :
    ∃ x y z w : ℕ, 1274 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 16, 24, 21, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1275 (ho : 1275 % 4 = 2) :
    ∃ x y z w : ℕ, 1275 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1276 (ho : 1276 % 4 = 2) :
    ∃ x y z w : ℕ, 1276 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1277 (ho : 1277 % 4 = 2) :
    ∃ x y z w : ℕ, 1277 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1278 (ho : 1278 % 4 = 2) :
    ∃ x y z w : ℕ, 1278 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 11, 31, 14, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1279 (ho : 1279 % 4 = 2) :
    ∃ x y z w : ℕ, 1279 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1280 (ho : 1280 % 4 = 2) :
    ∃ x y z w : ℕ, 1280 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1281 (ho : 1281 % 4 = 2) :
    ∃ x y z w : ℕ, 1281 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1282 (ho : 1282 % 4 = 2) :
    ∃ x y z w : ℕ, 1282 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 26, 22, 11, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1283 (ho : 1283 % 4 = 2) :
    ∃ x y z w : ℕ, 1283 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1284 (ho : 1284 % 4 = 2) :
    ∃ x y z w : ℕ, 1284 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1285 (ho : 1285 % 4 = 2) :
    ∃ x y z w : ℕ, 1285 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1286 (ho : 1286 % 4 = 2) :
    ∃ x y z w : ℕ, 1286 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 31, 17, by norm_num, ⟨51, by norm_num⟩⟩
private theorem exists_1287 (ho : 1287 % 4 = 2) :
    ∃ x y z w : ℕ, 1287 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1288 (ho : 1288 % 4 = 2) :
    ∃ x y z w : ℕ, 1288 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1289 (ho : 1289 % 4 = 2) :
    ∃ x y z w : ℕ, 1289 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1290 (ho : 1290 % 4 = 2) :
    ∃ x y z w : ℕ, 1290 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 27, 17, 16, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_1291 (ho : 1291 % 4 = 2) :
    ∃ x y z w : ℕ, 1291 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1292 (ho : 1292 % 4 = 2) :
    ∃ x y z w : ℕ, 1292 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1293 (ho : 1293 % 4 = 2) :
    ∃ x y z w : ℕ, 1293 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1294 (ho : 1294 % 4 = 2) :
    ∃ x y z w : ℕ, 1294 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 9, 27, 22, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_1295 (ho : 1295 % 4 = 2) :
    ∃ x y z w : ℕ, 1295 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1296 (ho : 1296 % 4 = 2) :
    ∃ x y z w : ℕ, 1296 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1297 (ho : 1297 % 4 = 2) :
    ∃ x y z w : ℕ, 1297 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1298 (ho : 1298 % 4 = 2) :
    ∃ x y z w : ℕ, 1298 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 34, 6, 9, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_1299 (ho : 1299 % 4 = 2) :
    ∃ x y z w : ℕ, 1299 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1300 (ho : 1300 % 4 = 2) :
    ∃ x y z w : ℕ, 1300 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1301 (ho : 1301 % 4 = 2) :
    ∃ x y z w : ℕ, 1301 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1302 (ho : 1302 % 4 = 2) :
    ∃ x y z w : ℕ, 1302 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 29, 21, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_1303 (ho : 1303 % 4 = 2) :
    ∃ x y z w : ℕ, 1303 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1304 (ho : 1304 % 4 = 2) :
    ∃ x y z w : ℕ, 1304 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1305 (ho : 1305 % 4 = 2) :
    ∃ x y z w : ℕ, 1305 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1306 (ho : 1306 % 4 = 2) :
    ∃ x y z w : ℕ, 1306 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 30, 6, 19, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1307 (ho : 1307 % 4 = 2) :
    ∃ x y z w : ℕ, 1307 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1308 (ho : 1308 % 4 = 2) :
    ∃ x y z w : ℕ, 1308 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1309 (ho : 1309 % 4 = 2) :
    ∃ x y z w : ℕ, 1309 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1310 (ho : 1310 % 4 = 2) :
    ∃ x y z w : ℕ, 1310 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 17, 27, 16, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_1311 (ho : 1311 % 4 = 2) :
    ∃ x y z w : ℕ, 1311 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1312 (ho : 1312 % 4 = 2) :
    ∃ x y z w : ℕ, 1312 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1313 (ho : 1313 % 4 = 2) :
    ∃ x y z w : ℕ, 1313 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1314 (ho : 1314 % 4 = 2) :
    ∃ x y z w : ℕ, 1314 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 0, 32, 17, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1315 (ho : 1315 % 4 = 2) :
    ∃ x y z w : ℕ, 1315 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1316 (ho : 1316 % 4 = 2) :
    ∃ x y z w : ℕ, 1316 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1317 (ho : 1317 % 4 = 2) :
    ∃ x y z w : ℕ, 1317 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1318 (ho : 1318 % 4 = 2) :
    ∃ x y z w : ℕ, 1318 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 28, 22, by norm_num, ⟨14, by norm_num⟩⟩
private theorem exists_1319 (ho : 1319 % 4 = 2) :
    ∃ x y z w : ℕ, 1319 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1320 (ho : 1320 % 4 = 2) :
    ∃ x y z w : ℕ, 1320 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1321 (ho : 1321 % 4 = 2) :
    ∃ x y z w : ℕ, 1321 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1322 (ho : 1322 % 4 = 2) :
    ∃ x y z w : ℕ, 1322 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 29, 15, 16, by norm_num, ⟨40, by norm_num⟩⟩
private theorem exists_1323 (ho : 1323 % 4 = 2) :
    ∃ x y z w : ℕ, 1323 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1324 (ho : 1324 % 4 = 2) :
    ∃ x y z w : ℕ, 1324 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1325 (ho : 1325 % 4 = 2) :
    ∃ x y z w : ℕ, 1325 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1326 (ho : 1326 % 4 = 2) :
    ∃ x y z w : ℕ, 1326 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 19, 17, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1327 (ho : 1327 % 4 = 2) :
    ∃ x y z w : ℕ, 1327 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1328 (ho : 1328 % 4 = 2) :
    ∃ x y z w : ℕ, 1328 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1329 (ho : 1329 % 4 = 2) :
    ∃ x y z w : ℕ, 1329 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1330 (ho : 1330 % 4 = 2) :
    ∃ x y z w : ℕ, 1330 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 26, 22, by norm_num, ⟨4, by norm_num⟩⟩
private theorem exists_1331 (ho : 1331 % 4 = 2) :
    ∃ x y z w : ℕ, 1331 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1332 (ho : 1332 % 4 = 2) :
    ∃ x y z w : ℕ, 1332 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1333 (ho : 1333 % 4 = 2) :
    ∃ x y z w : ℕ, 1333 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1334 (ho : 1334 % 4 = 2) :
    ∃ x y z w : ℕ, 1334 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 32, 9, 15, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1335 (ho : 1335 % 4 = 2) :
    ∃ x y z w : ℕ, 1335 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1336 (ho : 1336 % 4 = 2) :
    ∃ x y z w : ℕ, 1336 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1337 (ho : 1337 % 4 = 2) :
    ∃ x y z w : ℕ, 1337 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1338 (ho : 1338 % 4 = 2) :
    ∃ x y z w : ℕ, 1338 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 24, 20, 19, by norm_num, ⟨29, by norm_num⟩⟩
private theorem exists_1339 (ho : 1339 % 4 = 2) :
    ∃ x y z w : ℕ, 1339 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1340 (ho : 1340 % 4 = 2) :
    ∃ x y z w : ℕ, 1340 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1341 (ho : 1341 % 4 = 2) :
    ∃ x y z w : ℕ, 1341 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1342 (ho : 1342 % 4 = 2) :
    ∃ x y z w : ℕ, 1342 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 35, 7, by norm_num, ⟨77, by norm_num⟩⟩
private theorem exists_1343 (ho : 1343 % 4 = 2) :
    ∃ x y z w : ℕ, 1343 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1344 (ho : 1344 % 4 = 2) :
    ∃ x y z w : ℕ, 1344 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1345 (ho : 1345 % 4 = 2) :
    ∃ x y z w : ℕ, 1345 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1346 (ho : 1346 % 4 = 2) :
    ∃ x y z w : ℕ, 1346 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 9, 35, 6, by norm_num, ⟨78, by norm_num⟩⟩
private theorem exists_1347 (ho : 1347 % 4 = 2) :
    ∃ x y z w : ℕ, 1347 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1348 (ho : 1348 % 4 = 2) :
    ∃ x y z w : ℕ, 1348 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1349 (ho : 1349 % 4 = 2) :
    ∃ x y z w : ℕ, 1349 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1350 (ho : 1350 % 4 = 2) :
    ∃ x y z w : ℕ, 1350 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 25, 7, by norm_num, ⟨69, by norm_num⟩⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : n % 4 = 2) :
    ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → n % 4 = 2 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1350 < n → n % 4 = 2 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

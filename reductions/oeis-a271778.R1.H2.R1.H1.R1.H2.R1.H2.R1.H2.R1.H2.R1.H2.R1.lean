import OMAReductions.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a271778.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 (ho : 1201 % 2 = 1) :
    ∃ x y z w : ℕ, 1201 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 20, 20, 20, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1202 (ho : 1202 % 2 = 1) :
    ∃ x y z w : ℕ, 1202 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1203 (ho : 1203 % 2 = 1) :
    ∃ x y z w : ℕ, 1203 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 25, 20, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1204 (ho : 1204 % 2 = 1) :
    ∃ x y z w : ℕ, 1204 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1205 (ho : 1205 % 2 = 1) :
    ∃ x y z w : ℕ, 1205 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 12, 31, 8, by norm_num, ⟨69, by norm_num⟩⟩
private theorem exists_1206 (ho : 1206 % 2 = 1) :
    ∃ x y z w : ℕ, 1206 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1207 (ho : 1207 % 2 = 1) :
    ∃ x y z w : ℕ, 1207 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 23, 23, 10, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1208 (ho : 1208 % 2 = 1) :
    ∃ x y z w : ℕ, 1208 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1209 (ho : 1209 % 2 = 1) :
    ∃ x y z w : ℕ, 1209 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 20, 20, 20, by norm_num, ⟨3, by norm_num⟩⟩
private theorem exists_1210 (ho : 1210 % 2 = 1) :
    ∃ x y z w : ℕ, 1210 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1211 (ho : 1211 % 2 = 1) :
    ∃ x y z w : ℕ, 1211 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 31, 9, 13, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1212 (ho : 1212 % 2 = 1) :
    ∃ x y z w : ℕ, 1212 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1213 (ho : 1213 % 2 = 1) :
    ∃ x y z w : ℕ, 1213 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 27, 12, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1214 (ho : 1214 % 2 = 1) :
    ∃ x y z w : ℕ, 1214 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1215 (ho : 1215 % 2 = 1) :
    ∃ x y z w : ℕ, 1215 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 29, 5, 18, by norm_num, ⟨9, by norm_num⟩⟩
private theorem exists_1216 (ho : 1216 % 2 = 1) :
    ∃ x y z w : ℕ, 1216 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1217 (ho : 1217 % 2 = 1) :
    ∃ x y z w : ℕ, 1217 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨18, 24, 11, 14, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_1218 (ho : 1218 % 2 = 1) :
    ∃ x y z w : ℕ, 1218 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1219 (ho : 1219 % 2 = 1) :
    ∃ x y z w : ℕ, 1219 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 5, 32, 13, by norm_num, ⟨62, by norm_num⟩⟩
private theorem exists_1220 (ho : 1220 % 2 = 1) :
    ∃ x y z w : ℕ, 1220 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1221 (ho : 1221 % 2 = 1) :
    ∃ x y z w : ℕ, 1221 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 10, 31, 12, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1222 (ho : 1222 % 2 = 1) :
    ∃ x y z w : ℕ, 1222 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1223 (ho : 1223 % 2 = 1) :
    ∃ x y z w : ℕ, 1223 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 27, 13, 18, by norm_num, ⟨21, by norm_num⟩⟩
private theorem exists_1224 (ho : 1224 % 2 = 1) :
    ∃ x y z w : ℕ, 1224 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1225 (ho : 1225 % 2 = 1) :
    ∃ x y z w : ℕ, 1225 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 30, 15, 10, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_1226 (ho : 1226 % 2 = 1) :
    ∃ x y z w : ℕ, 1226 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1227 (ho : 1227 % 2 = 1) :
    ∃ x y z w : ℕ, 1227 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 28, 9, by norm_num, ⟨66, by norm_num⟩⟩
private theorem exists_1228 (ho : 1228 % 2 = 1) :
    ∃ x y z w : ℕ, 1228 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1229 (ho : 1229 % 2 = 1) :
    ∃ x y z w : ℕ, 1229 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 24, 19, 16, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1230 (ho : 1230 % 2 = 1) :
    ∃ x y z w : ℕ, 1230 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1231 (ho : 1231 % 2 = 1) :
    ∃ x y z w : ℕ, 1231 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 13, 26, 19, by norm_num, ⟨32, by norm_num⟩⟩
private theorem exists_1232 (ho : 1232 % 2 = 1) :
    ∃ x y z w : ℕ, 1232 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1233 (ho : 1233 % 2 = 1) :
    ∃ x y z w : ℕ, 1233 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 12, 32, 8, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1234 (ho : 1234 % 2 = 1) :
    ∃ x y z w : ℕ, 1234 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1235 (ho : 1235 % 2 = 1) :
    ∃ x y z w : ℕ, 1235 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 35, 3, 0, by norm_num, ⟨61, by norm_num⟩⟩
private theorem exists_1236 (ho : 1236 % 2 = 1) :
    ∃ x y z w : ℕ, 1236 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1237 (ho : 1237 % 2 = 1) :
    ∃ x y z w : ℕ, 1237 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 4, 31, 16, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1238 (ho : 1238 % 2 = 1) :
    ∃ x y z w : ℕ, 1238 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1239 (ho : 1239 % 2 = 1) :
    ∃ x y z w : ℕ, 1239 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 9, 31, 14, by norm_num, ⟨59, by norm_num⟩⟩
private theorem exists_1240 (ho : 1240 % 2 = 1) :
    ∃ x y z w : ℕ, 1240 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1241 (ho : 1241 % 2 = 1) :
    ∃ x y z w : ℕ, 1241 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 16, 30, 9, by norm_num, ⟨68, by norm_num⟩⟩
private theorem exists_1242 (ho : 1242 % 2 = 1) :
    ∃ x y z w : ℕ, 1242 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1243 (ho : 1243 % 2 = 1) :
    ∃ x y z w : ℕ, 1243 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 13, 28, 17, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_1244 (ho : 1244 % 2 = 1) :
    ∃ x y z w : ℕ, 1244 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1245 (ho : 1245 % 2 = 1) :
    ∃ x y z w : ℕ, 1245 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 30, 10, 14, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1246 (ho : 1246 % 2 = 1) :
    ∃ x y z w : ℕ, 1246 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1247 (ho : 1247 % 2 = 1) :
    ∃ x y z w : ℕ, 1247 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 3, 35, 3, by norm_num, ⟨78, by norm_num⟩⟩
private theorem exists_1248 (ho : 1248 % 2 = 1) :
    ∃ x y z w : ℕ, 1248 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1249 (ho : 1249 % 2 = 1) :
    ∃ x y z w : ℕ, 1249 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 34, 5, by norm_num, ⟨76, by norm_num⟩⟩
private theorem exists_1250 (ho : 1250 % 2 = 1) :
    ∃ x y z w : ℕ, 1250 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1251 (ho : 1251 % 2 = 1) :
    ∃ x y z w : ℕ, 1251 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 31, 1, 17, by norm_num, ⟨24, by norm_num⟩⟩
private theorem exists_1252 (ho : 1252 % 2 = 1) :
    ∃ x y z w : ℕ, 1252 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1253 (ho : 1253 % 2 = 1) :
    ∃ x y z w : ℕ, 1253 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 26, 24, 1, by norm_num, ⟨70, by norm_num⟩⟩
private theorem exists_1254 (ho : 1254 % 2 = 1) :
    ∃ x y z w : ℕ, 1254 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1255 (ho : 1255 % 2 = 1) :
    ∃ x y z w : ℕ, 1255 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 17, 26, 17, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1256 (ho : 1256 % 2 = 1) :
    ∃ x y z w : ℕ, 1256 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1257 (ho : 1257 % 2 = 1) :
    ∃ x y z w : ℕ, 1257 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 34, 10, 0, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1258 (ho : 1258 % 2 = 1) :
    ∃ x y z w : ℕ, 1258 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1259 (ho : 1259 % 2 = 1) :
    ∃ x y z w : ℕ, 1259 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 1, 33, 13, by norm_num, ⟨64, by norm_num⟩⟩
private theorem exists_1260 (ho : 1260 % 2 = 1) :
    ∃ x y z w : ℕ, 1260 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1261 (ho : 1261 % 2 = 1) :
    ∃ x y z w : ℕ, 1261 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 30, 6, 18, by norm_num, ⟨17, by norm_num⟩⟩
private theorem exists_1262 (ho : 1262 % 2 = 1) :
    ∃ x y z w : ℕ, 1262 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1263 (ho : 1263 % 2 = 1) :
    ∃ x y z w : ℕ, 1263 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 33, 2, 13, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1264 (ho : 1264 % 2 = 1) :
    ∃ x y z w : ℕ, 1264 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1265 (ho : 1265 % 2 = 1) :
    ∃ x y z w : ℕ, 1265 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 32, 6, 13, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1266 (ho : 1266 % 2 = 1) :
    ∃ x y z w : ℕ, 1266 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1267 (ho : 1267 % 2 = 1) :
    ∃ x y z w : ℕ, 1267 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨7, 1, 31, 16, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1268 (ho : 1268 % 2 = 1) :
    ∃ x y z w : ℕ, 1268 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1269 (ho : 1269 % 2 = 1) :
    ∃ x y z w : ℕ, 1269 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 0, 28, 22, by norm_num, ⟨7, by norm_num⟩⟩
private theorem exists_1270 (ho : 1270 % 2 = 1) :
    ∃ x y z w : ℕ, 1270 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1271 (ho : 1271 % 2 = 1) :
    ∃ x y z w : ℕ, 1271 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 31, 15, 9, by norm_num, ⟨58, by norm_num⟩⟩
private theorem exists_1272 (ho : 1272 % 2 = 1) :
    ∃ x y z w : ℕ, 1272 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1273 (ho : 1273 % 2 = 1) :
    ∃ x y z w : ℕ, 1273 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 12, 30, 15, by norm_num, ⟨56, by norm_num⟩⟩
private theorem exists_1274 (ho : 1274 % 2 = 1) :
    ∃ x y z w : ℕ, 1274 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1275 (ho : 1275 % 2 = 1) :
    ∃ x y z w : ℕ, 1275 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 35, 5, 5, by norm_num, ⟨60, by norm_num⟩⟩
private theorem exists_1276 (ho : 1276 % 2 = 1) :
    ∃ x y z w : ℕ, 1276 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1277 (ho : 1277 % 2 = 1) :
    ∃ x y z w : ℕ, 1277 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 0, 11, by norm_num, ⟨50, by norm_num⟩⟩
private theorem exists_1278 (ho : 1278 % 2 = 1) :
    ∃ x y z w : ℕ, 1278 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1279 (ho : 1279 % 2 = 1) :
    ∃ x y z w : ℕ, 1279 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 7, 35, 2, by norm_num, ⟨79, by norm_num⟩⟩
private theorem exists_1280 (ho : 1280 % 2 = 1) :
    ∃ x y z w : ℕ, 1280 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1281 (ho : 1281 % 2 = 1) :
    ∃ x y z w : ℕ, 1281 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 30, 19, 2, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1282 (ho : 1282 % 2 = 1) :
    ∃ x y z w : ℕ, 1282 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1283 (ho : 1283 % 2 = 1) :
    ∃ x y z w : ℕ, 1283 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 19, 21, 20, by norm_num, ⟨13, by norm_num⟩⟩
private theorem exists_1284 (ho : 1284 % 2 = 1) :
    ∃ x y z w : ℕ, 1284 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1285 (ho : 1285 % 2 = 1) :
    ∃ x y z w : ℕ, 1285 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨8, 34, 1, 8, by norm_num, ⟨55, by norm_num⟩⟩
private theorem exists_1286 (ho : 1286 % 2 = 1) :
    ∃ x y z w : ℕ, 1286 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1287 (ho : 1287 % 2 = 1) :
    ∃ x y z w : ℕ, 1287 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 27, 15, 18, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_1288 (ho : 1288 % 2 = 1) :
    ∃ x y z w : ℕ, 1288 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1289 (ho : 1289 % 2 = 1) :
    ∃ x y z w : ℕ, 1289 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 18, 25, 18, by norm_num, ⟨39, by norm_num⟩⟩
private theorem exists_1290 (ho : 1290 % 2 = 1) :
    ∃ x y z w : ℕ, 1290 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1291 (ho : 1291 % 2 = 1) :
    ∃ x y z w : ℕ, 1291 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 33, 9, 11, by norm_num, ⟨52, by norm_num⟩⟩
private theorem exists_1292 (ho : 1292 % 2 = 1) :
    ∃ x y z w : ℕ, 1292 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1293 (ho : 1293 % 2 = 1) :
    ∃ x y z w : ℕ, 1293 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 2, 35, 8, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1294 (ho : 1294 % 2 = 1) :
    ∃ x y z w : ℕ, 1294 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1295 (ho : 1295 % 2 = 1) :
    ∃ x y z w : ℕ, 1295 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 11, 27, 21, by norm_num, ⟨22, by norm_num⟩⟩
private theorem exists_1296 (ho : 1296 % 2 = 1) :
    ∃ x y z w : ℕ, 1296 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1297 (ho : 1297 % 2 = 1) :
    ∃ x y z w : ℕ, 1297 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 32, 16, 4, by norm_num, ⟨65, by norm_num⟩⟩
private theorem exists_1298 (ho : 1298 % 2 = 1) :
    ∃ x y z w : ℕ, 1298 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1299 (ho : 1299 % 2 = 1) :
    ∃ x y z w : ℕ, 1299 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 1, 35, 8, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1300 (ho : 1300 % 2 = 1) :
    ∃ x y z w : ℕ, 1300 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1301 (ho : 1301 % 2 = 1) :
    ∃ x y z w : ℕ, 1301 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 8, 33, 12, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1302 (ho : 1302 % 2 = 1) :
    ∃ x y z w : ℕ, 1302 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1303 (ho : 1303 % 2 = 1) :
    ∃ x y z w : ℕ, 1303 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 19, 29, 10, by norm_num, ⟨67, by norm_num⟩⟩
private theorem exists_1304 (ho : 1304 % 2 = 1) :
    ∃ x y z w : ℕ, 1304 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1305 (ho : 1305 % 2 = 1) :
    ∃ x y z w : ℕ, 1305 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 24, 23, 14, by norm_num, ⟨53, by norm_num⟩⟩
private theorem exists_1306 (ho : 1306 % 2 = 1) :
    ∃ x y z w : ℕ, 1306 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1307 (ho : 1307 % 2 = 1) :
    ∃ x y z w : ℕ, 1307 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 13, 27, 20, by norm_num, ⟨31, by norm_num⟩⟩
private theorem exists_1308 (ho : 1308 % 2 = 1) :
    ∃ x y z w : ℕ, 1308 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1309 (ho : 1309 % 2 = 1) :
    ∃ x y z w : ℕ, 1309 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 4, 28, 22, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1310 (ho : 1310 % 2 = 1) :
    ∃ x y z w : ℕ, 1310 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1311 (ho : 1311 % 2 = 1) :
    ∃ x y z w : ℕ, 1311 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 19, 18, by norm_num, ⟨33, by norm_num⟩⟩
private theorem exists_1312 (ho : 1312 % 2 = 1) :
    ∃ x y z w : ℕ, 1312 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1313 (ho : 1313 % 2 = 1) :
    ∃ x y z w : ℕ, 1313 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 36, 4, 0, by norm_num, ⟨63, by norm_num⟩⟩
private theorem exists_1314 (ho : 1314 % 2 = 1) :
    ∃ x y z w : ℕ, 1314 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1315 (ho : 1315 % 2 = 1) :
    ∃ x y z w : ℕ, 1315 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 25, 17, 20, by norm_num, ⟨11, by norm_num⟩⟩
private theorem exists_1316 (ho : 1316 % 2 = 1) :
    ∃ x y z w : ℕ, 1316 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1317 (ho : 1317 % 2 = 1) :
    ∃ x y z w : ℕ, 1317 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨6, 16, 25, 20, by norm_num, ⟨27, by norm_num⟩⟩
private theorem exists_1318 (ho : 1318 % 2 = 1) :
    ∃ x y z w : ℕ, 1318 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1319 (ho : 1319 % 2 = 1) :
    ∃ x y z w : ℕ, 1319 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨5, 23, 21, 18, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_1320 (ho : 1320 % 2 = 1) :
    ∃ x y z w : ℕ, 1320 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1321 (ho : 1321 % 2 = 1) :
    ∃ x y z w : ℕ, 1321 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨2, 32, 2, 17, by norm_num, ⟨28, by norm_num⟩⟩
private theorem exists_1322 (ho : 1322 % 2 = 1) :
    ∃ x y z w : ℕ, 1322 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1323 (ho : 1323 % 2 = 1) :
    ∃ x y z w : ℕ, 1323 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 21, 21, 21, by norm_num, ⟨0, by norm_num⟩⟩
private theorem exists_1324 (ho : 1324 % 2 = 1) :
    ∃ x y z w : ℕ, 1324 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1325 (ho : 1325 % 2 = 1) :
    ∃ x y z w : ℕ, 1325 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 34, 0, 13, by norm_num, ⟨46, by norm_num⟩⟩
private theorem exists_1326 (ho : 1326 % 2 = 1) :
    ∃ x y z w : ℕ, 1326 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1327 (ho : 1327 % 2 = 1) :
    ∃ x y z w : ℕ, 1327 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 1, 35, 10, by norm_num, ⟨73, by norm_num⟩⟩
private theorem exists_1328 (ho : 1328 % 2 = 1) :
    ∃ x y z w : ℕ, 1328 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1329 (ho : 1329 % 2 = 1) :
    ∃ x y z w : ℕ, 1329 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 22, 29, 2, by norm_num, ⟨75, by norm_num⟩⟩
private theorem exists_1330 (ho : 1330 % 2 = 1) :
    ∃ x y z w : ℕ, 1330 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1331 (ho : 1331 % 2 = 1) :
    ∃ x y z w : ℕ, 1331 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨3, 31, 0, 19, by norm_num, ⟨2, by norm_num⟩⟩
private theorem exists_1332 (ho : 1332 % 2 = 1) :
    ∃ x y z w : ℕ, 1332 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1333 (ho : 1333 % 2 = 1) :
    ∃ x y z w : ℕ, 1333 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 26, 25, 4, by norm_num, ⟨71, by norm_num⟩⟩
private theorem exists_1334 (ho : 1334 % 2 = 1) :
    ∃ x y z w : ℕ, 1334 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1335 (ho : 1335 % 2 = 1) :
    ∃ x y z w : ℕ, 1335 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 3, 29, 22, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1336 (ho : 1336 % 2 = 1) :
    ∃ x y z w : ℕ, 1336 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1337 (ho : 1337 % 2 = 1) :
    ∃ x y z w : ℕ, 1337 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 26, 18, 16, by norm_num, ⟨41, by norm_num⟩⟩
private theorem exists_1338 (ho : 1338 % 2 = 1) :
    ∃ x y z w : ℕ, 1338 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1339 (ho : 1339 % 2 = 1) :
    ∃ x y z w : ℕ, 1339 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 1, 31, 19, by norm_num, ⟨44, by norm_num⟩⟩
private theorem exists_1340 (ho : 1340 % 2 = 1) :
    ∃ x y z w : ℕ, 1340 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1341 (ho : 1341 % 2 = 1) :
    ∃ x y z w : ℕ, 1341 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 18, 24, 21, by norm_num, ⟨18, by norm_num⟩⟩
private theorem exists_1342 (ho : 1342 % 2 = 1) :
    ∃ x y z w : ℕ, 1342 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1343 (ho : 1343 % 2 = 1) :
    ∃ x y z w : ℕ, 1343 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨9, 7, 27, 22, by norm_num, ⟨1, by norm_num⟩⟩
private theorem exists_1344 (ho : 1344 % 2 = 1) :
    ∃ x y z w : ℕ, 1344 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1345 (ho : 1345 % 2 = 1) :
    ∃ x y z w : ℕ, 1345 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨4, 2, 29, 22, by norm_num, ⟨19, by norm_num⟩⟩
private theorem exists_1346 (ho : 1346 % 2 = 1) :
    ∃ x y z w : ℕ, 1346 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1347 (ho : 1347 % 2 = 1) :
    ∃ x y z w : ℕ, 1347 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨1, 33, 1, 16, by norm_num, ⟨35, by norm_num⟩⟩
private theorem exists_1348 (ho : 1348 % 2 = 1) :
    ∃ x y z w : ℕ, 1348 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)
private theorem exists_1349 (ho : 1349 % 2 = 1) :
    ∃ x y z w : ℕ, 1349 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  ⟨0, 6, 32, 17, by norm_num, ⟨54, by norm_num⟩⟩
private theorem exists_1350 (ho : 1350 % 2 = 1) :
    ∃ x y z w : ℕ, 1350 = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ) :=
  absurd ho (by decide)

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : n % 2 = 1) :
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : n % 2 = 1) :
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : n % 2 = 1) :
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : n % 2 = 1) :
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : n % 2 = 1) :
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : n % 2 = 1) :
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

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : n % 2 = 1) :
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

def H2 : Prop := ∀ n : ℕ, 1350 < n → n % 2 = 1 → ∃ x y z w : ℕ, n = x^2+y^2+z^2+w^2 ∧ IsSquare (x^2+3*y^2+5*z^2-8*w^2 : ℤ)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a271778_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

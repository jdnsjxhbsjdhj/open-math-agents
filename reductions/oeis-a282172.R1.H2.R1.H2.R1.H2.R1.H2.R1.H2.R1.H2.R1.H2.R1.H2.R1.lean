import OMAReductions.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_1201 (ho : Odd 1201) : ∃ a b c d e : ℕ, 1201 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 10, 16, by norm_num [tet]⟩
private theorem exists_1202 (ho : Odd 1202) : ∃ a b c d e : ℕ, 1202 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1203 (ho : Odd 1203) : ∃ a b c d e : ℕ, 1203 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 10, 17, by norm_num [tet]⟩
private theorem exists_1204 (ho : Odd 1204) : ∃ a b c d e : ℕ, 1204 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1205 (ho : Odd 1205) : ∃ a b c d e : ℕ, 1205 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 14, 14, by norm_num [tet]⟩
private theorem exists_1206 (ho : Odd 1206) : ∃ a b c d e : ℕ, 1206 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1207 (ho : Odd 1207) : ∃ a b c d e : ℕ, 1207 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 6, 18, by norm_num [tet]⟩
private theorem exists_1208 (ho : Odd 1208) : ∃ a b c d e : ℕ, 1208 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1209 (ho : Odd 1209) : ∃ a b c d e : ℕ, 1209 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 10, 17, by norm_num [tet]⟩
private theorem exists_1210 (ho : Odd 1210) : ∃ a b c d e : ℕ, 1210 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1211 (ho : Odd 1211) : ∃ a b c d e : ℕ, 1211 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 5, 18, by norm_num [tet]⟩
private theorem exists_1212 (ho : Odd 1212) : ∃ a b c d e : ℕ, 1212 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1213 (ho : Odd 1213) : ∃ a b c d e : ℕ, 1213 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 10, 17, by norm_num [tet]⟩
private theorem exists_1214 (ho : Odd 1214) : ∃ a b c d e : ℕ, 1214 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1215 (ho : Odd 1215) : ∃ a b c d e : ℕ, 1215 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 12, 16, by norm_num [tet]⟩
private theorem exists_1216 (ho : Odd 1216) : ∃ a b c d e : ℕ, 1216 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1217 (ho : Odd 1217) : ∃ a b c d e : ℕ, 1217 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 6, 18, by norm_num [tet]⟩
private theorem exists_1218 (ho : Odd 1218) : ∃ a b c d e : ℕ, 1218 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1219 (ho : Odd 1219) : ∃ a b c d e : ℕ, 1219 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 13, 15, by norm_num [tet]⟩
private theorem exists_1220 (ho : Odd 1220) : ∃ a b c d e : ℕ, 1220 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1221 (ho : Odd 1221) : ∃ a b c d e : ℕ, 1221 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 9, 10, 16, by norm_num [tet]⟩
private theorem exists_1222 (ho : Odd 1222) : ∃ a b c d e : ℕ, 1222 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1223 (ho : Odd 1223) : ∃ a b c d e : ℕ, 1223 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 8, 11, 16, by norm_num [tet]⟩
private theorem exists_1224 (ho : Odd 1224) : ∃ a b c d e : ℕ, 1224 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1225 (ho : Odd 1225) : ∃ a b c d e : ℕ, 1225 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 7, 18, by norm_num [tet]⟩
private theorem exists_1226 (ho : Odd 1226) : ∃ a b c d e : ℕ, 1226 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1227 (ho : Odd 1227) : ∃ a b c d e : ℕ, 1227 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 1, 7, 18, by norm_num [tet]⟩
private theorem exists_1228 (ho : Odd 1228) : ∃ a b c d e : ℕ, 1228 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1229 (ho : Odd 1229) : ∃ a b c d e : ℕ, 1229 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 7, 18, by norm_num [tet]⟩
private theorem exists_1230 (ho : Odd 1230) : ∃ a b c d e : ℕ, 1230 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1231 (ho : Odd 1231) : ∃ a b c d e : ℕ, 1231 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 6, 18, by norm_num [tet]⟩
private theorem exists_1232 (ho : Odd 1232) : ∃ a b c d e : ℕ, 1232 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1233 (ho : Odd 1233) : ∃ a b c d e : ℕ, 1233 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 5, 6, 18, by norm_num [tet]⟩
private theorem exists_1234 (ho : Odd 1234) : ∃ a b c d e : ℕ, 1234 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1235 (ho : Odd 1235) : ∃ a b c d e : ℕ, 1235 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 10, 13, 14, by norm_num [tet]⟩
private theorem exists_1236 (ho : Odd 1236) : ∃ a b c d e : ℕ, 1236 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1237 (ho : Odd 1237) : ∃ a b c d e : ℕ, 1237 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 12, 16, by norm_num [tet]⟩
private theorem exists_1238 (ho : Odd 1238) : ∃ a b c d e : ℕ, 1238 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1239 (ho : Odd 1239) : ∃ a b c d e : ℕ, 1239 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 10, 13, 14, by norm_num [tet]⟩
private theorem exists_1240 (ho : Odd 1240) : ∃ a b c d e : ℕ, 1240 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1241 (ho : Odd 1241) : ∃ a b c d e : ℕ, 1241 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 14, 15, by norm_num [tet]⟩
private theorem exists_1242 (ho : Odd 1242) : ∃ a b c d e : ℕ, 1242 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1243 (ho : Odd 1243) : ∃ a b c d e : ℕ, 1243 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 1, 1, 14, 15, by norm_num [tet]⟩
private theorem exists_1244 (ho : Odd 1244) : ∃ a b c d e : ℕ, 1244 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1245 (ho : Odd 1245) : ∃ a b c d e : ℕ, 1245 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 10, 17, by norm_num [tet]⟩
private theorem exists_1246 (ho : Odd 1246) : ∃ a b c d e : ℕ, 1246 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1247 (ho : Odd 1247) : ∃ a b c d e : ℕ, 1247 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 6, 6, 13, 15, by norm_num [tet]⟩
private theorem exists_1248 (ho : Odd 1248) : ∃ a b c d e : ℕ, 1248 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1249 (ho : Odd 1249) : ∃ a b c d e : ℕ, 1249 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 10, 17, by norm_num [tet]⟩
private theorem exists_1250 (ho : Odd 1250) : ∃ a b c d e : ℕ, 1250 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1251 (ho : Odd 1251) : ∃ a b c d e : ℕ, 1251 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 14, 15, by norm_num [tet]⟩
private theorem exists_1252 (ho : Odd 1252) : ∃ a b c d e : ℕ, 1252 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1253 (ho : Odd 1253) : ∃ a b c d e : ℕ, 1253 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 6, 18, by norm_num [tet]⟩
private theorem exists_1254 (ho : Odd 1254) : ∃ a b c d e : ℕ, 1254 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1255 (ho : Odd 1255) : ∃ a b c d e : ℕ, 1255 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 11, 17, by norm_num [tet]⟩
private theorem exists_1256 (ho : Odd 1256) : ∃ a b c d e : ℕ, 1256 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1257 (ho : Odd 1257) : ∃ a b c d e : ℕ, 1257 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 11, 17, by norm_num [tet]⟩
private theorem exists_1258 (ho : Odd 1258) : ∃ a b c d e : ℕ, 1258 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1259 (ho : Odd 1259) : ∃ a b c d e : ℕ, 1259 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 11, 17, by norm_num [tet]⟩
private theorem exists_1260 (ho : Odd 1260) : ∃ a b c d e : ℕ, 1260 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1261 (ho : Odd 1261) : ∃ a b c d e : ℕ, 1261 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 8, 18, by norm_num [tet]⟩
private theorem exists_1262 (ho : Odd 1262) : ∃ a b c d e : ℕ, 1262 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1263 (ho : Odd 1263) : ∃ a b c d e : ℕ, 1263 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 11, 17, by norm_num [tet]⟩
private theorem exists_1264 (ho : Odd 1264) : ∃ a b c d e : ℕ, 1264 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1265 (ho : Odd 1265) : ∃ a b c d e : ℕ, 1265 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 11, 17, by norm_num [tet]⟩
private theorem exists_1266 (ho : Odd 1266) : ∃ a b c d e : ℕ, 1266 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1267 (ho : Odd 1267) : ∃ a b c d e : ℕ, 1267 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 11, 16, by norm_num [tet]⟩
private theorem exists_1268 (ho : Odd 1268) : ∃ a b c d e : ℕ, 1268 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1269 (ho : Odd 1269) : ∃ a b c d e : ℕ, 1269 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 11, 17, by norm_num [tet]⟩
private theorem exists_1270 (ho : Odd 1270) : ∃ a b c d e : ℕ, 1270 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1271 (ho : Odd 1271) : ∃ a b c d e : ℕ, 1271 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 13, 16, by norm_num [tet]⟩
private theorem exists_1272 (ho : Odd 1272) : ∃ a b c d e : ℕ, 1272 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1273 (ho : Odd 1273) : ∃ a b c d e : ℕ, 1273 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 10, 17, by norm_num [tet]⟩
private theorem exists_1274 (ho : Odd 1274) : ∃ a b c d e : ℕ, 1274 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1275 (ho : Odd 1275) : ∃ a b c d e : ℕ, 1275 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 13, 16, by norm_num [tet]⟩
private theorem exists_1276 (ho : Odd 1276) : ∃ a b c d e : ℕ, 1276 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1277 (ho : Odd 1277) : ∃ a b c d e : ℕ, 1277 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 10, 17, by norm_num [tet]⟩
private theorem exists_1278 (ho : Odd 1278) : ∃ a b c d e : ℕ, 1278 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1279 (ho : Odd 1279) : ∃ a b c d e : ℕ, 1279 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 13, 16, by norm_num [tet]⟩
private theorem exists_1280 (ho : Odd 1280) : ∃ a b c d e : ℕ, 1280 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1281 (ho : Odd 1281) : ∃ a b c d e : ℕ, 1281 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 13, 16, by norm_num [tet]⟩
private theorem exists_1282 (ho : Odd 1282) : ∃ a b c d e : ℕ, 1282 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1283 (ho : Odd 1283) : ∃ a b c d e : ℕ, 1283 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 7, 10, 17, by norm_num [tet]⟩
private theorem exists_1284 (ho : Odd 1284) : ∃ a b c d e : ℕ, 1284 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1285 (ho : Odd 1285) : ∃ a b c d e : ℕ, 1285 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 14, 14, by norm_num [tet]⟩
private theorem exists_1286 (ho : Odd 1286) : ∃ a b c d e : ℕ, 1286 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1287 (ho : Odd 1287) : ∃ a b c d e : ℕ, 1287 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 9, 11, 16, by norm_num [tet]⟩
private theorem exists_1288 (ho : Odd 1288) : ∃ a b c d e : ℕ, 1288 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1289 (ho : Odd 1289) : ∃ a b c d e : ℕ, 1289 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 12, 12, 14, by norm_num [tet]⟩
private theorem exists_1290 (ho : Odd 1290) : ∃ a b c d e : ℕ, 1290 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1291 (ho : Odd 1291) : ∃ a b c d e : ℕ, 1291 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 13, 16, by norm_num [tet]⟩
private theorem exists_1292 (ho : Odd 1292) : ∃ a b c d e : ℕ, 1292 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1293 (ho : Odd 1293) : ∃ a b c d e : ℕ, 1293 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 7, 10, 17, by norm_num [tet]⟩
private theorem exists_1294 (ho : Odd 1294) : ∃ a b c d e : ℕ, 1294 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1295 (ho : Odd 1295) : ∃ a b c d e : ℕ, 1295 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 8, 18, by norm_num [tet]⟩
private theorem exists_1296 (ho : Odd 1296) : ∃ a b c d e : ℕ, 1296 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1297 (ho : Odd 1297) : ∃ a b c d e : ℕ, 1297 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 14, 15, by norm_num [tet]⟩
private theorem exists_1298 (ho : Odd 1298) : ∃ a b c d e : ℕ, 1298 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1299 (ho : Odd 1299) : ∃ a b c d e : ℕ, 1299 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 9, 17, by norm_num [tet]⟩
private theorem exists_1300 (ho : Odd 1300) : ∃ a b c d e : ℕ, 1300 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1301 (ho : Odd 1301) : ∃ a b c d e : ℕ, 1301 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 11, 13, 14, by norm_num [tet]⟩
private theorem exists_1302 (ho : Odd 1302) : ∃ a b c d e : ℕ, 1302 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1303 (ho : Odd 1303) : ∃ a b c d e : ℕ, 1303 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 9, 9, 17, by norm_num [tet]⟩
private theorem exists_1304 (ho : Odd 1304) : ∃ a b c d e : ℕ, 1304 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1305 (ho : Odd 1305) : ∃ a b c d e : ℕ, 1305 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 9, 18, by norm_num [tet]⟩
private theorem exists_1306 (ho : Odd 1306) : ∃ a b c d e : ℕ, 1306 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1307 (ho : Odd 1307) : ∃ a b c d e : ℕ, 1307 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 9, 18, by norm_num [tet]⟩
private theorem exists_1308 (ho : Odd 1308) : ∃ a b c d e : ℕ, 1308 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1309 (ho : Odd 1309) : ∃ a b c d e : ℕ, 1309 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 9, 18, by norm_num [tet]⟩
private theorem exists_1310 (ho : Odd 1310) : ∃ a b c d e : ℕ, 1310 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1311 (ho : Odd 1311) : ∃ a b c d e : ℕ, 1311 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 11, 17, by norm_num [tet]⟩
private theorem exists_1312 (ho : Odd 1312) : ∃ a b c d e : ℕ, 1312 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1313 (ho : Odd 1313) : ∃ a b c d e : ℕ, 1313 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 9, 18, by norm_num [tet]⟩
private theorem exists_1314 (ho : Odd 1314) : ∃ a b c d e : ℕ, 1314 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1315 (ho : Odd 1315) : ∃ a b c d e : ℕ, 1315 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 9, 18, by norm_num [tet]⟩
private theorem exists_1316 (ho : Odd 1316) : ∃ a b c d e : ℕ, 1316 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1317 (ho : Odd 1317) : ∃ a b c d e : ℕ, 1317 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 8, 18, by norm_num [tet]⟩
private theorem exists_1318 (ho : Odd 1318) : ∃ a b c d e : ℕ, 1318 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1319 (ho : Odd 1319) : ∃ a b c d e : ℕ, 1319 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 9, 18, by norm_num [tet]⟩
private theorem exists_1320 (ho : Odd 1320) : ∃ a b c d e : ℕ, 1320 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1321 (ho : Odd 1321) : ∃ a b c d e : ℕ, 1321 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 6, 11, 17, by norm_num [tet]⟩
private theorem exists_1322 (ho : Odd 1322) : ∃ a b c d e : ℕ, 1322 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1323 (ho : Odd 1323) : ∃ a b c d e : ℕ, 1323 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 10, 11, 16, by norm_num [tet]⟩
private theorem exists_1324 (ho : Odd 1324) : ∃ a b c d e : ℕ, 1324 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1325 (ho : Odd 1325) : ∃ a b c d e : ℕ, 1325 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 9, 18, by norm_num [tet]⟩
private theorem exists_1326 (ho : Odd 1326) : ∃ a b c d e : ℕ, 1326 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1327 (ho : Odd 1327) : ∃ a b c d e : ℕ, 1327 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 13, 16, by norm_num [tet]⟩
private theorem exists_1328 (ho : Odd 1328) : ∃ a b c d e : ℕ, 1328 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1329 (ho : Odd 1329) : ∃ a b c d e : ℕ, 1329 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 9, 18, by norm_num [tet]⟩
private theorem exists_1330 (ho : Odd 1330) : ∃ a b c d e : ℕ, 1330 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1331 (ho : Odd 1331) : ∃ a b c d e : ℕ, 1331 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 1, 19, by norm_num [tet]⟩
private theorem exists_1332 (ho : Odd 1332) : ∃ a b c d e : ℕ, 1332 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1333 (ho : Odd 1333) : ∃ a b c d e : ℕ, 1333 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 12, 17, by norm_num [tet]⟩
private theorem exists_1334 (ho : Odd 1334) : ∃ a b c d e : ℕ, 1334 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1335 (ho : Odd 1335) : ∃ a b c d e : ℕ, 1335 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 2, 19, by norm_num [tet]⟩
private theorem exists_1336 (ho : Odd 1336) : ∃ a b c d e : ℕ, 1336 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1337 (ho : Odd 1337) : ∃ a b c d e : ℕ, 1337 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 12, 17, by norm_num [tet]⟩
private theorem exists_1338 (ho : Odd 1338) : ∃ a b c d e : ℕ, 1338 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1339 (ho : Odd 1339) : ∃ a b c d e : ℕ, 1339 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 11, 17, by norm_num [tet]⟩
private theorem exists_1340 (ho : Odd 1340) : ∃ a b c d e : ℕ, 1340 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1341 (ho : Odd 1341) : ∃ a b c d e : ℕ, 1341 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 3, 19, by norm_num [tet]⟩
private theorem exists_1342 (ho : Odd 1342) : ∃ a b c d e : ℕ, 1342 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1343 (ho : Odd 1343) : ∃ a b c d e : ℕ, 1343 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 12, 17, by norm_num [tet]⟩
private theorem exists_1344 (ho : Odd 1344) : ∃ a b c d e : ℕ, 1344 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1345 (ho : Odd 1345) : ∃ a b c d e : ℕ, 1345 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 9, 12, 16, by norm_num [tet]⟩
private theorem exists_1346 (ho : Odd 1346) : ∃ a b c d e : ℕ, 1346 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1347 (ho : Odd 1347) : ∃ a b c d e : ℕ, 1347 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 12, 17, by norm_num [tet]⟩
private theorem exists_1348 (ho : Odd 1348) : ∃ a b c d e : ℕ, 1348 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)
private theorem exists_1349 (ho : Odd 1349) : ∃ a b c d e : ℕ, 1349 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 9, 12, 16, by norm_num [tet]⟩
private theorem exists_1350 (ho : Odd 1350) : ∃ a b c d e : ℕ, 1350 = tet a + tet b + tet c + tet d + tet e :=
  absurd ho (by decide)

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : Odd n) :
    ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e := by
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 1350 < n → Odd n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

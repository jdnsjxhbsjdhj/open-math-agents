import OMAReductions.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282172.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a282172

private theorem exists_1201 (he : Even 1201) : ∃ a b c d e : ℕ, 1201 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1202 (he : Even 1202) : ∃ a b c d e : ℕ, 1202 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 9, 10, 16, by norm_num [tet]⟩
private theorem exists_1203 (he : Even 1203) : ∃ a b c d e : ℕ, 1203 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1204 (he : Even 1204) : ∃ a b c d e : ℕ, 1204 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 14, 14, by norm_num [tet]⟩
private theorem exists_1205 (he : Even 1205) : ∃ a b c d e : ℕ, 1205 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1206 (he : Even 1206) : ∃ a b c d e : ℕ, 1206 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 6, 18, by norm_num [tet]⟩
private theorem exists_1207 (he : Even 1207) : ∃ a b c d e : ℕ, 1207 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1208 (he : Even 1208) : ∃ a b c d e : ℕ, 1208 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 7, 14, 14, by norm_num [tet]⟩
private theorem exists_1209 (he : Even 1209) : ∃ a b c d e : ℕ, 1209 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1210 (he : Even 1210) : ∃ a b c d e : ℕ, 1210 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 5, 18, by norm_num [tet]⟩
private theorem exists_1211 (he : Even 1211) : ∃ a b c d e : ℕ, 1211 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1212 (he : Even 1212) : ∃ a b c d e : ℕ, 1212 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 6, 8, 10, 16, by norm_num [tet]⟩
private theorem exists_1213 (he : Even 1213) : ∃ a b c d e : ℕ, 1213 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1214 (he : Even 1214) : ∃ a b c d e : ℕ, 1214 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 5, 18, by norm_num [tet]⟩
private theorem exists_1215 (he : Even 1215) : ∃ a b c d e : ℕ, 1215 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1216 (he : Even 1216) : ∃ a b c d e : ℕ, 1216 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 6, 18, by norm_num [tet]⟩
private theorem exists_1217 (he : Even 1217) : ∃ a b c d e : ℕ, 1217 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1218 (he : Even 1218) : ∃ a b c d e : ℕ, 1218 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 9, 17, by norm_num [tet]⟩
private theorem exists_1219 (he : Even 1219) : ∃ a b c d e : ℕ, 1219 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1220 (he : Even 1220) : ∃ a b c d e : ℕ, 1220 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 7, 13, 15, by norm_num [tet]⟩
private theorem exists_1221 (he : Even 1221) : ∃ a b c d e : ℕ, 1221 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1222 (he : Even 1222) : ∃ a b c d e : ℕ, 1222 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 11, 16, by norm_num [tet]⟩
private theorem exists_1223 (he : Even 1223) : ∃ a b c d e : ℕ, 1223 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1224 (he : Even 1224) : ∃ a b c d e : ℕ, 1224 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 7, 18, by norm_num [tet]⟩
private theorem exists_1225 (he : Even 1225) : ∃ a b c d e : ℕ, 1225 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1226 (he : Even 1226) : ∃ a b c d e : ℕ, 1226 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 7, 18, by norm_num [tet]⟩
private theorem exists_1227 (he : Even 1227) : ∃ a b c d e : ℕ, 1227 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1228 (he : Even 1228) : ∃ a b c d e : ℕ, 1228 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 7, 18, by norm_num [tet]⟩
private theorem exists_1229 (he : Even 1229) : ∃ a b c d e : ℕ, 1229 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1230 (he : Even 1230) : ∃ a b c d e : ℕ, 1230 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 4, 5, 5, 18, by norm_num [tet]⟩
private theorem exists_1231 (he : Even 1231) : ∃ a b c d e : ℕ, 1231 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1232 (he : Even 1232) : ∃ a b c d e : ℕ, 1232 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 5, 6, 18, by norm_num [tet]⟩
private theorem exists_1233 (he : Even 1233) : ∃ a b c d e : ℕ, 1233 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1234 (he : Even 1234) : ∃ a b c d e : ℕ, 1234 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 7, 18, by norm_num [tet]⟩
private theorem exists_1235 (he : Even 1235) : ∃ a b c d e : ℕ, 1235 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1236 (he : Even 1236) : ∃ a b c d e : ℕ, 1236 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 12, 16, by norm_num [tet]⟩
private theorem exists_1237 (he : Even 1237) : ∃ a b c d e : ℕ, 1237 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1238 (he : Even 1238) : ∃ a b c d e : ℕ, 1238 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 3, 7, 18, by norm_num [tet]⟩
private theorem exists_1239 (he : Even 1239) : ∃ a b c d e : ℕ, 1239 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1240 (he : Even 1240) : ∃ a b c d e : ℕ, 1240 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 14, 15, by norm_num [tet]⟩
private theorem exists_1241 (he : Even 1241) : ∃ a b c d e : ℕ, 1241 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1242 (he : Even 1242) : ∃ a b c d e : ℕ, 1242 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 14, 15, by norm_num [tet]⟩
private theorem exists_1243 (he : Even 1243) : ∃ a b c d e : ℕ, 1243 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1244 (he : Even 1244) : ∃ a b c d e : ℕ, 1244 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 14, 15, by norm_num [tet]⟩
private theorem exists_1245 (he : Even 1245) : ∃ a b c d e : ℕ, 1245 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1246 (he : Even 1246) : ∃ a b c d e : ℕ, 1246 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 10, 17, by norm_num [tet]⟩
private theorem exists_1247 (he : Even 1247) : ∃ a b c d e : ℕ, 1247 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1248 (he : Even 1248) : ∃ a b c d e : ℕ, 1248 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 14, 15, by norm_num [tet]⟩
private theorem exists_1249 (he : Even 1249) : ∃ a b c d e : ℕ, 1249 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1250 (he : Even 1250) : ∃ a b c d e : ℕ, 1250 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 14, 15, by norm_num [tet]⟩
private theorem exists_1251 (he : Even 1251) : ∃ a b c d e : ℕ, 1251 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1252 (he : Even 1252) : ∃ a b c d e : ℕ, 1252 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 6, 18, by norm_num [tet]⟩
private theorem exists_1253 (he : Even 1253) : ∃ a b c d e : ℕ, 1253 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1254 (he : Even 1254) : ∃ a b c d e : ℕ, 1254 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 9, 17, by norm_num [tet]⟩
private theorem exists_1255 (he : Even 1255) : ∃ a b c d e : ℕ, 1255 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1256 (he : Even 1256) : ∃ a b c d e : ℕ, 1256 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 11, 17, by norm_num [tet]⟩
private theorem exists_1257 (he : Even 1257) : ∃ a b c d e : ℕ, 1257 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1258 (he : Even 1258) : ∃ a b c d e : ℕ, 1258 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 8, 9, 17, by norm_num [tet]⟩
private theorem exists_1259 (he : Even 1259) : ∃ a b c d e : ℕ, 1259 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1260 (he : Even 1260) : ∃ a b c d e : ℕ, 1260 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 8, 18, by norm_num [tet]⟩
private theorem exists_1261 (he : Even 1261) : ∃ a b c d e : ℕ, 1261 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1262 (he : Even 1262) : ∃ a b c d e : ℕ, 1262 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 8, 18, by norm_num [tet]⟩
private theorem exists_1263 (he : Even 1263) : ∃ a b c d e : ℕ, 1263 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1264 (he : Even 1264) : ∃ a b c d e : ℕ, 1264 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 8, 18, by norm_num [tet]⟩
private theorem exists_1265 (he : Even 1265) : ∃ a b c d e : ℕ, 1265 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1266 (he : Even 1266) : ∃ a b c d e : ℕ, 1266 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 11, 17, by norm_num [tet]⟩
private theorem exists_1267 (he : Even 1267) : ∃ a b c d e : ℕ, 1267 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1268 (he : Even 1268) : ∃ a b c d e : ℕ, 1268 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 9, 11, 16, by norm_num [tet]⟩
private theorem exists_1269 (he : Even 1269) : ∃ a b c d e : ℕ, 1269 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1270 (he : Even 1270) : ∃ a b c d e : ℕ, 1270 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 3, 8, 18, by norm_num [tet]⟩
private theorem exists_1271 (he : Even 1271) : ∃ a b c d e : ℕ, 1271 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1272 (he : Even 1272) : ∃ a b c d e : ℕ, 1272 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 13, 16, by norm_num [tet]⟩
private theorem exists_1273 (he : Even 1273) : ∃ a b c d e : ℕ, 1273 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1274 (he : Even 1274) : ∃ a b c d e : ℕ, 1274 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 12, 13, 13, by norm_num [tet]⟩
private theorem exists_1275 (he : Even 1275) : ∃ a b c d e : ℕ, 1275 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1276 (he : Even 1276) : ∃ a b c d e : ℕ, 1276 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 13, 16, by norm_num [tet]⟩
private theorem exists_1277 (he : Even 1277) : ∃ a b c d e : ℕ, 1277 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1278 (he : Even 1278) : ∃ a b c d e : ℕ, 1278 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 12, 13, 13, by norm_num [tet]⟩
private theorem exists_1279 (he : Even 1279) : ∃ a b c d e : ℕ, 1279 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1280 (he : Even 1280) : ∃ a b c d e : ℕ, 1280 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 4, 8, 18, by norm_num [tet]⟩
private theorem exists_1281 (he : Even 1281) : ∃ a b c d e : ℕ, 1281 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1282 (he : Even 1282) : ∃ a b c d e : ℕ, 1282 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 3, 13, 16, by norm_num [tet]⟩
private theorem exists_1283 (he : Even 1283) : ∃ a b c d e : ℕ, 1283 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1284 (he : Even 1284) : ∃ a b c d e : ℕ, 1284 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 4, 8, 18, by norm_num [tet]⟩
private theorem exists_1285 (he : Even 1285) : ∃ a b c d e : ℕ, 1285 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1286 (he : Even 1286) : ∃ a b c d e : ℕ, 1286 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 9, 14, 14, by norm_num [tet]⟩
private theorem exists_1287 (he : Even 1287) : ∃ a b c d e : ℕ, 1287 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1288 (he : Even 1288) : ∃ a b c d e : ℕ, 1288 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 12, 12, 14, by norm_num [tet]⟩
private theorem exists_1289 (he : Even 1289) : ∃ a b c d e : ℕ, 1289 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1290 (he : Even 1290) : ∃ a b c d e : ℕ, 1290 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 5, 11, 17, by norm_num [tet]⟩
private theorem exists_1291 (he : Even 1291) : ∃ a b c d e : ℕ, 1291 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1292 (he : Even 1292) : ∃ a b c d e : ℕ, 1292 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 13, 16, by norm_num [tet]⟩
private theorem exists_1293 (he : Even 1293) : ∃ a b c d e : ℕ, 1293 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1294 (he : Even 1294) : ∃ a b c d e : ℕ, 1294 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 5, 11, 17, by norm_num [tet]⟩
private theorem exists_1295 (he : Even 1295) : ∃ a b c d e : ℕ, 1295 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1296 (he : Even 1296) : ∃ a b c d e : ℕ, 1296 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 14, 15, by norm_num [tet]⟩
private theorem exists_1297 (he : Even 1297) : ∃ a b c d e : ℕ, 1297 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1298 (he : Even 1298) : ∃ a b c d e : ℕ, 1298 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 12, 12, 14, by norm_num [tet]⟩
private theorem exists_1299 (he : Even 1299) : ∃ a b c d e : ℕ, 1299 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1300 (he : Even 1300) : ∃ a b c d e : ℕ, 1300 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 8, 12, 16, by norm_num [tet]⟩
private theorem exists_1301 (he : Even 1301) : ∃ a b c d e : ℕ, 1301 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1302 (he : Even 1302) : ∃ a b c d e : ℕ, 1302 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 11, 13, 14, by norm_num [tet]⟩
private theorem exists_1303 (he : Even 1303) : ∃ a b c d e : ℕ, 1303 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1304 (he : Even 1304) : ∃ a b c d e : ℕ, 1304 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 8, 12, 16, by norm_num [tet]⟩
private theorem exists_1305 (he : Even 1305) : ∃ a b c d e : ℕ, 1305 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1306 (he : Even 1306) : ∃ a b c d e : ℕ, 1306 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 9, 18, by norm_num [tet]⟩
private theorem exists_1307 (he : Even 1307) : ∃ a b c d e : ℕ, 1307 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1308 (he : Even 1308) : ∃ a b c d e : ℕ, 1308 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 7, 18, by norm_num [tet]⟩
private theorem exists_1309 (he : Even 1309) : ∃ a b c d e : ℕ, 1309 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1310 (he : Even 1310) : ∃ a b c d e : ℕ, 1310 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 2, 9, 18, by norm_num [tet]⟩
private theorem exists_1311 (he : Even 1311) : ∃ a b c d e : ℕ, 1311 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1312 (he : Even 1312) : ∃ a b c d e : ℕ, 1312 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 11, 17, by norm_num [tet]⟩
private theorem exists_1313 (he : Even 1313) : ∃ a b c d e : ℕ, 1313 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1314 (he : Even 1314) : ∃ a b c d e : ℕ, 1314 = tet a + tet b + tet c + tet d + tet e :=
  ⟨1, 2, 2, 9, 18, by norm_num [tet]⟩
private theorem exists_1315 (he : Even 1315) : ∃ a b c d e : ℕ, 1315 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1316 (he : Even 1316) : ∃ a b c d e : ℕ, 1316 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 6, 8, 18, by norm_num [tet]⟩
private theorem exists_1317 (he : Even 1317) : ∃ a b c d e : ℕ, 1317 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1318 (he : Even 1318) : ∃ a b c d e : ℕ, 1318 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 3, 7, 7, 18, by norm_num [tet]⟩
private theorem exists_1319 (he : Even 1319) : ∃ a b c d e : ℕ, 1319 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1320 (he : Even 1320) : ∃ a b c d e : ℕ, 1320 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 6, 8, 18, by norm_num [tet]⟩
private theorem exists_1321 (he : Even 1321) : ∃ a b c d e : ℕ, 1321 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1322 (he : Even 1322) : ∃ a b c d e : ℕ, 1322 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 10, 11, 16, by norm_num [tet]⟩
private theorem exists_1323 (he : Even 1323) : ∃ a b c d e : ℕ, 1323 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1324 (he : Even 1324) : ∃ a b c d e : ℕ, 1324 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 7, 14, 15, by norm_num [tet]⟩
private theorem exists_1325 (he : Even 1325) : ∃ a b c d e : ℕ, 1325 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1326 (he : Even 1326) : ∃ a b c d e : ℕ, 1326 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 4, 9, 18, by norm_num [tet]⟩
private theorem exists_1327 (he : Even 1327) : ∃ a b c d e : ℕ, 1327 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1328 (he : Even 1328) : ∃ a b c d e : ℕ, 1328 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 6, 13, 16, by norm_num [tet]⟩
private theorem exists_1329 (he : Even 1329) : ∃ a b c d e : ℕ, 1329 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1330 (he : Even 1330) : ∃ a b c d e : ℕ, 1330 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 0, 19, by norm_num [tet]⟩
private theorem exists_1331 (he : Even 1331) : ∃ a b c d e : ℕ, 1331 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1332 (he : Even 1332) : ∃ a b c d e : ℕ, 1332 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 1, 1, 19, by norm_num [tet]⟩
private theorem exists_1333 (he : Even 1333) : ∃ a b c d e : ℕ, 1333 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1334 (he : Even 1334) : ∃ a b c d e : ℕ, 1334 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 2, 19, by norm_num [tet]⟩
private theorem exists_1335 (he : Even 1335) : ∃ a b c d e : ℕ, 1335 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1336 (he : Even 1336) : ∃ a b c d e : ℕ, 1336 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 2, 19, by norm_num [tet]⟩
private theorem exists_1337 (he : Even 1337) : ∃ a b c d e : ℕ, 1337 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1338 (he : Even 1338) : ∃ a b c d e : ℕ, 1338 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 2, 19, by norm_num [tet]⟩
private theorem exists_1339 (he : Even 1339) : ∃ a b c d e : ℕ, 1339 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1340 (he : Even 1340) : ∃ a b c d e : ℕ, 1340 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 3, 19, by norm_num [tet]⟩
private theorem exists_1341 (he : Even 1341) : ∃ a b c d e : ℕ, 1341 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1342 (he : Even 1342) : ∃ a b c d e : ℕ, 1342 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 1, 3, 19, by norm_num [tet]⟩
private theorem exists_1343 (he : Even 1343) : ∃ a b c d e : ℕ, 1343 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1344 (he : Even 1344) : ∃ a b c d e : ℕ, 1344 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 2, 3, 19, by norm_num [tet]⟩
private theorem exists_1345 (he : Even 1345) : ∃ a b c d e : ℕ, 1345 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1346 (he : Even 1346) : ∃ a b c d e : ℕ, 1346 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 1, 9, 12, 16, by norm_num [tet]⟩
private theorem exists_1347 (he : Even 1347) : ∃ a b c d e : ℕ, 1347 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1348 (he : Even 1348) : ∃ a b c d e : ℕ, 1348 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 2, 2, 3, 19, by norm_num [tet]⟩
private theorem exists_1349 (he : Even 1349) : ∃ a b c d e : ℕ, 1349 = tet a + tet b + tet c + tet d + tet e :=
  absurd he (by decide)
private theorem exists_1350 (he : Even 1350) : ∃ a b c d e : ℕ, 1350 = tet a + tet b + tet c + tet d + tet e :=
  ⟨0, 0, 0, 4, 19, by norm_num [tet]⟩

private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : Even n) :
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
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : Even n) :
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
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : Even n) :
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
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : Even n) :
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
private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : Even n) :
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
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : Even n) :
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

private theorem of_range (n : ℕ) (hlo : 1201 ≤ n) (hN : n ≤ 1350) (h0 : Even n) :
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

def H1 : Prop := ∀ n : ℕ, 1200 < n → n ≤ 1350 → Even n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

def H2 : Prop := ∀ n : ℕ, 1350 < n → Even n → ∃ a b c d e : ℕ, n = tet a + tet b + tet c + tet d + tet e

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1201 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1350
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a282172_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

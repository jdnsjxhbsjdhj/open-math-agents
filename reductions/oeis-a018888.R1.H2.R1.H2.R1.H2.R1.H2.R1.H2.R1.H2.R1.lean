import OMAReductions.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a018888.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1354 (cases in [1205, 1354]). -/

namespace OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a018888

private theorem exists_1205 (h8 : ¬ 8 ∣ 1205) : SumSevenCubes 1205 :=
  ⟨![10, 5, 4, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1206 (h8 : ¬ 8 ∣ 1206) : SumSevenCubes 1206 :=
  ⟨![10, 5, 4, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1207 (h8 : ¬ 8 ∣ 1207) : SumSevenCubes 1207 :=
  ⟨![10, 5, 4, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1208 (h8 : ¬ 8 ∣ 1208) : SumSevenCubes 1208 :=
  absurd (by decide) h8
private theorem exists_1209 (h8 : ¬ 8 ∣ 1209) : SumSevenCubes 1209 :=
  ⟨![10, 4, 4, 4, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1210 (h8 : ¬ 8 ∣ 1210) : SumSevenCubes 1210 :=
  ⟨![10, 4, 4, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1211 (h8 : ¬ 8 ∣ 1211) : SumSevenCubes 1211 :=
  ⟨![9, 6, 5, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1212 (h8 : ¬ 8 ∣ 1212) : SumSevenCubes 1212 :=
  ⟨![9, 6, 6, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1213 (h8 : ¬ 8 ∣ 1213) : SumSevenCubes 1213 :=
  ⟨![10, 5, 4, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1214 (h8 : ¬ 8 ∣ 1214) : SumSevenCubes 1214 :=
  ⟨![10, 5, 4, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1215 (h8 : ¬ 8 ∣ 1215) : SumSevenCubes 1215 :=
  ⟨![10, 5, 3, 3, 3, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1216 (h8 : ¬ 8 ∣ 1216) : SumSevenCubes 1216 :=
  absurd (by decide) h8
private theorem exists_1217 (h8 : ¬ 8 ∣ 1217) : SumSevenCubes 1217 :=
  ⟨![10, 6, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1218 (h8 : ¬ 8 ∣ 1218) : SumSevenCubes 1218 :=
  ⟨![10, 6, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1219 (h8 : ¬ 8 ∣ 1219) : SumSevenCubes 1219 :=
  ⟨![10, 6, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1220 (h8 : ¬ 8 ∣ 1220) : SumSevenCubes 1220 :=
  ⟨![10, 6, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1221 (h8 : ¬ 8 ∣ 1221) : SumSevenCubes 1221 :=
  ⟨![10, 6, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1222 (h8 : ¬ 8 ∣ 1222) : SumSevenCubes 1222 :=
  ⟨![10, 5, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1223 (h8 : ¬ 8 ∣ 1223) : SumSevenCubes 1223 :=
  ⟨![9, 6, 6, 3, 3, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1224 (h8 : ¬ 8 ∣ 1224) : SumSevenCubes 1224 :=
  absurd (by decide) h8
private theorem exists_1225 (h8 : ¬ 8 ∣ 1225) : SumSevenCubes 1225 :=
  ⟨![10, 6, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1226 (h8 : ¬ 8 ∣ 1226) : SumSevenCubes 1226 :=
  ⟨![10, 6, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1227 (h8 : ¬ 8 ∣ 1227) : SumSevenCubes 1227 :=
  ⟨![10, 6, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1228 (h8 : ¬ 8 ∣ 1228) : SumSevenCubes 1228 :=
  ⟨![10, 6, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1229 (h8 : ¬ 8 ∣ 1229) : SumSevenCubes 1229 :=
  ⟨![9, 7, 5, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1230 (h8 : ¬ 8 ∣ 1230) : SumSevenCubes 1230 :=
  ⟨![9, 6, 5, 5, 3, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1231 (h8 : ¬ 8 ∣ 1231) : SumSevenCubes 1231 :=
  ⟨![9, 6, 6, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1232 (h8 : ¬ 8 ∣ 1232) : SumSevenCubes 1232 :=
  absurd (by decide) h8
private theorem exists_1233 (h8 : ¬ 8 ∣ 1233) : SumSevenCubes 1233 :=
  ⟨![10, 6, 2, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1234 (h8 : ¬ 8 ∣ 1234) : SumSevenCubes 1234 :=
  ⟨![10, 6, 2, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1235 (h8 : ¬ 8 ∣ 1235) : SumSevenCubes 1235 :=
  ⟨![10, 6, 2, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1236 (h8 : ¬ 8 ∣ 1236) : SumSevenCubes 1236 :=
  ⟨![10, 4, 4, 3, 3, 3, 3], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1237 (h8 : ¬ 8 ∣ 1237) : SumSevenCubes 1237 :=
  ⟨![9, 5, 5, 5, 5, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1238 (h8 : ¬ 8 ∣ 1238) : SumSevenCubes 1238 :=
  ⟨![9, 6, 5, 5, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1239 (h8 : ¬ 8 ∣ 1239) : SumSevenCubes 1239 :=
  ⟨![8, 7, 6, 5, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1240 (h8 : ¬ 8 ∣ 1240) : SumSevenCubes 1240 :=
  absurd (by decide) h8
private theorem exists_1241 (h8 : ¬ 8 ∣ 1241) : SumSevenCubes 1241 :=
  ⟨![10, 6, 2, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1242 (h8 : ¬ 8 ∣ 1242) : SumSevenCubes 1242 :=
  ⟨![10, 6, 2, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1243 (h8 : ¬ 8 ∣ 1243) : SumSevenCubes 1243 :=
  ⟨![10, 6, 3, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1244 (h8 : ¬ 8 ∣ 1244) : SumSevenCubes 1244 :=
  ⟨![10, 6, 3, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1245 (h8 : ¬ 8 ∣ 1245) : SumSevenCubes 1245 :=
  ⟨![10, 6, 3, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1246 (h8 : ¬ 8 ∣ 1246) : SumSevenCubes 1246 :=
  ⟨![10, 6, 3, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1247 (h8 : ¬ 8 ∣ 1247) : SumSevenCubes 1247 :=
  ⟨![10, 6, 3, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1248 (h8 : ¬ 8 ∣ 1248) : SumSevenCubes 1248 :=
  absurd (by decide) h8
private theorem exists_1249 (h8 : ¬ 8 ∣ 1249) : SumSevenCubes 1249 :=
  ⟨![10, 6, 2, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1250 (h8 : ¬ 8 ∣ 1250) : SumSevenCubes 1250 :=
  ⟨![10, 5, 5, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1251 (h8 : ¬ 8 ∣ 1251) : SumSevenCubes 1251 :=
  ⟨![10, 6, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1252 (h8 : ¬ 8 ∣ 1252) : SumSevenCubes 1252 :=
  ⟨![10, 6, 3, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1253 (h8 : ¬ 8 ∣ 1253) : SumSevenCubes 1253 :=
  ⟨![10, 6, 3, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1254 (h8 : ¬ 8 ∣ 1254) : SumSevenCubes 1254 :=
  ⟨![10, 6, 3, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1255 (h8 : ¬ 8 ∣ 1255) : SumSevenCubes 1255 :=
  ⟨![10, 5, 4, 4, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1256 (h8 : ¬ 8 ∣ 1256) : SumSevenCubes 1256 :=
  absurd (by decide) h8
private theorem exists_1257 (h8 : ¬ 8 ∣ 1257) : SumSevenCubes 1257 :=
  ⟨![10, 4, 4, 4, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1258 (h8 : ¬ 8 ∣ 1258) : SumSevenCubes 1258 :=
  ⟨![10, 5, 5, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1259 (h8 : ¬ 8 ∣ 1259) : SumSevenCubes 1259 :=
  ⟨![10, 6, 3, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1260 (h8 : ¬ 8 ∣ 1260) : SumSevenCubes 1260 :=
  ⟨![10, 6, 3, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1261 (h8 : ¬ 8 ∣ 1261) : SumSevenCubes 1261 :=
  ⟨![10, 6, 3, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1262 (h8 : ¬ 8 ∣ 1262) : SumSevenCubes 1262 :=
  ⟨![10, 5, 4, 4, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1263 (h8 : ¬ 8 ∣ 1263) : SumSevenCubes 1263 :=
  ⟨![10, 5, 4, 4, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1264 (h8 : ¬ 8 ∣ 1264) : SumSevenCubes 1264 :=
  absurd (by decide) h8
private theorem exists_1265 (h8 : ¬ 8 ∣ 1265) : SumSevenCubes 1265 :=
  ⟨![10, 4, 4, 4, 4, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1266 (h8 : ¬ 8 ∣ 1266) : SumSevenCubes 1266 :=
  ⟨![10, 5, 5, 2, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1267 (h8 : ¬ 8 ∣ 1267) : SumSevenCubes 1267 :=
  ⟨![10, 6, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1268 (h8 : ¬ 8 ∣ 1268) : SumSevenCubes 1268 :=
  ⟨![10, 6, 3, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1269 (h8 : ¬ 8 ∣ 1269) : SumSevenCubes 1269 :=
  ⟨![10, 5, 4, 4, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1270 (h8 : ¬ 8 ∣ 1270) : SumSevenCubes 1270 :=
  ⟨![10, 6, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1271 (h8 : ¬ 8 ∣ 1271) : SumSevenCubes 1271 :=
  ⟨![10, 6, 3, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1272 (h8 : ¬ 8 ∣ 1272) : SumSevenCubes 1272 :=
  absurd (by decide) h8
private theorem exists_1273 (h8 : ¬ 8 ∣ 1273) : SumSevenCubes 1273 :=
  ⟨![10, 6, 3, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1274 (h8 : ¬ 8 ∣ 1274) : SumSevenCubes 1274 :=
  ⟨![10, 5, 5, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1275 (h8 : ¬ 8 ∣ 1275) : SumSevenCubes 1275 :=
  ⟨![10, 6, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1276 (h8 : ¬ 8 ∣ 1276) : SumSevenCubes 1276 :=
  ⟨![9, 8, 3, 2, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1277 (h8 : ¬ 8 ∣ 1277) : SumSevenCubes 1277 :=
  ⟨![10, 5, 5, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1278 (h8 : ¬ 8 ∣ 1278) : SumSevenCubes 1278 :=
  ⟨![10, 6, 3, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1279 (h8 : ¬ 8 ∣ 1279) : SumSevenCubes 1279 :=
  ⟨![10, 6, 3, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1280 (h8 : ¬ 8 ∣ 1280) : SumSevenCubes 1280 :=
  absurd (by decide) h8
private theorem exists_1281 (h8 : ¬ 8 ∣ 1281) : SumSevenCubes 1281 :=
  ⟨![10, 6, 4, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1282 (h8 : ¬ 8 ∣ 1282) : SumSevenCubes 1282 :=
  ⟨![10, 6, 4, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1283 (h8 : ¬ 8 ∣ 1283) : SumSevenCubes 1283 :=
  ⟨![10, 6, 4, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1284 (h8 : ¬ 8 ∣ 1284) : SumSevenCubes 1284 :=
  ⟨![10, 6, 4, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1285 (h8 : ¬ 8 ∣ 1285) : SumSevenCubes 1285 :=
  ⟨![10, 5, 5, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1286 (h8 : ¬ 8 ∣ 1286) : SumSevenCubes 1286 :=
  ⟨![10, 6, 3, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1287 (h8 : ¬ 8 ∣ 1287) : SumSevenCubes 1287 :=
  ⟨![10, 6, 3, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1288 (h8 : ¬ 8 ∣ 1288) : SumSevenCubes 1288 :=
  absurd (by decide) h8
private theorem exists_1289 (h8 : ¬ 8 ∣ 1289) : SumSevenCubes 1289 :=
  ⟨![10, 6, 4, 2, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1290 (h8 : ¬ 8 ∣ 1290) : SumSevenCubes 1290 :=
  ⟨![10, 6, 4, 2, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1291 (h8 : ¬ 8 ∣ 1291) : SumSevenCubes 1291 :=
  ⟨![10, 6, 4, 2, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1292 (h8 : ¬ 8 ∣ 1292) : SumSevenCubes 1292 :=
  ⟨![9, 8, 3, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1293 (h8 : ¬ 8 ∣ 1293) : SumSevenCubes 1293 :=
  ⟨![10, 5, 5, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1294 (h8 : ¬ 8 ∣ 1294) : SumSevenCubes 1294 :=
  ⟨![10, 6, 3, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1295 (h8 : ¬ 8 ∣ 1295) : SumSevenCubes 1295 :=
  ⟨![9, 8, 3, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1296 (h8 : ¬ 8 ∣ 1296) : SumSevenCubes 1296 :=
  absurd (by decide) h8
private theorem exists_1297 (h8 : ¬ 8 ∣ 1297) : SumSevenCubes 1297 :=
  ⟨![10, 6, 4, 2, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1298 (h8 : ¬ 8 ∣ 1298) : SumSevenCubes 1298 :=
  ⟨![10, 6, 4, 2, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1299 (h8 : ¬ 8 ∣ 1299) : SumSevenCubes 1299 :=
  ⟨![10, 6, 3, 3, 3, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1300 (h8 : ¬ 8 ∣ 1300) : SumSevenCubes 1300 :=
  ⟨![9, 8, 3, 2, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1301 (h8 : ¬ 8 ∣ 1301) : SumSevenCubes 1301 :=
  ⟨![10, 5, 5, 3, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1302 (h8 : ¬ 8 ∣ 1302) : SumSevenCubes 1302 :=
  ⟨![9, 6, 6, 5, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1303 (h8 : ¬ 8 ∣ 1303) : SumSevenCubes 1303 :=
  ⟨![9, 8, 3, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1304 (h8 : ¬ 8 ∣ 1304) : SumSevenCubes 1304 :=
  absurd (by decide) h8
private theorem exists_1305 (h8 : ¬ 8 ∣ 1305) : SumSevenCubes 1305 :=
  ⟨![10, 6, 4, 2, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1306 (h8 : ¬ 8 ∣ 1306) : SumSevenCubes 1306 :=
  ⟨![10, 6, 3, 3, 3, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1307 (h8 : ¬ 8 ∣ 1307) : SumSevenCubes 1307 :=
  ⟨![10, 6, 4, 3, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1308 (h8 : ¬ 8 ∣ 1308) : SumSevenCubes 1308 :=
  ⟨![10, 6, 4, 3, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1309 (h8 : ¬ 8 ∣ 1309) : SumSevenCubes 1309 :=
  ⟨![10, 6, 4, 3, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1310 (h8 : ¬ 8 ∣ 1310) : SumSevenCubes 1310 :=
  ⟨![10, 6, 4, 3, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1311 (h8 : ¬ 8 ∣ 1311) : SumSevenCubes 1311 :=
  ⟨![9, 8, 3, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1312 (h8 : ¬ 8 ∣ 1312) : SumSevenCubes 1312 :=
  absurd (by decide) h8
private theorem exists_1313 (h8 : ¬ 8 ∣ 1313) : SumSevenCubes 1313 :=
  ⟨![10, 6, 3, 3, 3, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1314 (h8 : ¬ 8 ∣ 1314) : SumSevenCubes 1314 :=
  ⟨![10, 5, 5, 4, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1315 (h8 : ¬ 8 ∣ 1315) : SumSevenCubes 1315 :=
  ⟨![10, 6, 4, 3, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1316 (h8 : ¬ 8 ∣ 1316) : SumSevenCubes 1316 :=
  ⟨![10, 6, 4, 3, 2, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1317 (h8 : ¬ 8 ∣ 1317) : SumSevenCubes 1317 :=
  ⟨![10, 6, 4, 3, 2, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1318 (h8 : ¬ 8 ∣ 1318) : SumSevenCubes 1318 :=
  ⟨![10, 5, 4, 4, 4, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1319 (h8 : ¬ 8 ∣ 1319) : SumSevenCubes 1319 :=
  ⟨![10, 5, 4, 4, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1320 (h8 : ¬ 8 ∣ 1320) : SumSevenCubes 1320 :=
  absurd (by decide) h8
private theorem exists_1321 (h8 : ¬ 8 ∣ 1321) : SumSevenCubes 1321 :=
  ⟨![10, 4, 4, 4, 4, 4, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1322 (h8 : ¬ 8 ∣ 1322) : SumSevenCubes 1322 :=
  ⟨![10, 5, 5, 4, 2, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1323 (h8 : ¬ 8 ∣ 1323) : SumSevenCubes 1323 :=
  ⟨![10, 6, 4, 3, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1324 (h8 : ¬ 8 ∣ 1324) : SumSevenCubes 1324 :=
  ⟨![10, 6, 4, 3, 2, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1325 (h8 : ¬ 8 ∣ 1325) : SumSevenCubes 1325 :=
  ⟨![10, 6, 3, 3, 3, 3, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1326 (h8 : ¬ 8 ∣ 1326) : SumSevenCubes 1326 :=
  ⟨![10, 5, 4, 4, 4, 2, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1327 (h8 : ¬ 8 ∣ 1327) : SumSevenCubes 1327 :=
  ⟨![9, 7, 5, 4, 4, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1328 (h8 : ¬ 8 ∣ 1328) : SumSevenCubes 1328 :=
  absurd (by decide) h8
private theorem exists_1329 (h8 : ¬ 8 ∣ 1329) : SumSevenCubes 1329 :=
  ⟨![9, 8, 4, 2, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1330 (h8 : ¬ 8 ∣ 1330) : SumSevenCubes 1330 :=
  ⟨![10, 5, 5, 4, 2, 2, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1331 (h8 : ¬ 8 ∣ 1331) : SumSevenCubes 1331 :=
  ⟨![11, 0, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1332 (h8 : ¬ 8 ∣ 1332) : SumSevenCubes 1332 :=
  ⟨![11, 1, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1333 (h8 : ¬ 8 ∣ 1333) : SumSevenCubes 1333 :=
  ⟨![11, 1, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1334 (h8 : ¬ 8 ∣ 1334) : SumSevenCubes 1334 :=
  ⟨![11, 1, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1335 (h8 : ¬ 8 ∣ 1335) : SumSevenCubes 1335 :=
  ⟨![11, 1, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1336 (h8 : ¬ 8 ∣ 1336) : SumSevenCubes 1336 :=
  absurd (by decide) h8
private theorem exists_1337 (h8 : ¬ 8 ∣ 1337) : SumSevenCubes 1337 :=
  ⟨![11, 1, 1, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1338 (h8 : ¬ 8 ∣ 1338) : SumSevenCubes 1338 :=
  ⟨![10, 5, 5, 4, 2, 2, 2], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1339 (h8 : ¬ 8 ∣ 1339) : SumSevenCubes 1339 :=
  ⟨![11, 2, 0, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1340 (h8 : ¬ 8 ∣ 1340) : SumSevenCubes 1340 :=
  ⟨![11, 2, 1, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1341 (h8 : ¬ 8 ∣ 1341) : SumSevenCubes 1341 :=
  ⟨![11, 2, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1342 (h8 : ¬ 8 ∣ 1342) : SumSevenCubes 1342 :=
  ⟨![11, 2, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1343 (h8 : ¬ 8 ∣ 1343) : SumSevenCubes 1343 :=
  ⟨![11, 2, 1, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1344 (h8 : ¬ 8 ∣ 1344) : SumSevenCubes 1344 :=
  absurd (by decide) h8
private theorem exists_1345 (h8 : ¬ 8 ∣ 1345) : SumSevenCubes 1345 :=
  ⟨![10, 7, 1, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1346 (h8 : ¬ 8 ∣ 1346) : SumSevenCubes 1346 :=
  ⟨![10, 7, 1, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1347 (h8 : ¬ 8 ∣ 1347) : SumSevenCubes 1347 :=
  ⟨![11, 2, 2, 0, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1348 (h8 : ¬ 8 ∣ 1348) : SumSevenCubes 1348 :=
  ⟨![11, 2, 2, 1, 0, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1349 (h8 : ¬ 8 ∣ 1349) : SumSevenCubes 1349 :=
  ⟨![11, 2, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1350 (h8 : ¬ 8 ∣ 1350) : SumSevenCubes 1350 :=
  ⟨![11, 2, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1351 (h8 : ¬ 8 ∣ 1351) : SumSevenCubes 1351 :=
  ⟨![11, 2, 2, 1, 1, 1, 1], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1352 (h8 : ¬ 8 ∣ 1352) : SumSevenCubes 1352 :=
  absurd (by decide) h8
private theorem exists_1353 (h8 : ¬ 8 ∣ 1353) : SumSevenCubes 1353 :=
  ⟨![10, 7, 2, 1, 1, 0, 0], by simp [Fin.sum_univ_succ]⟩
private theorem exists_1354 (h8 : ¬ 8 ∣ 1354) : SumSevenCubes 1354 :=
  ⟨![10, 7, 2, 1, 1, 1, 0], by simp [Fin.sum_univ_succ]⟩

private theorem block_1205_1229 (n : ℕ) (hlo : 1205 ≤ n) (hhi : n ≤ 1229) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1226 h0
  · exact exists_1227 h0
  · exact exists_1228 h0
  · exact exists_1229 h0
private theorem block_1230_1254 (n : ℕ) (hlo : 1230 ≤ n) (hhi : n ≤ 1254) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1251 h0
  · exact exists_1252 h0
  · exact exists_1253 h0
  · exact exists_1254 h0
private theorem block_1255_1279 (n : ℕ) (hlo : 1255 ≤ n) (hhi : n ≤ 1279) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1276 h0
  · exact exists_1277 h0
  · exact exists_1278 h0
  · exact exists_1279 h0
private theorem block_1280_1304 (n : ℕ) (hlo : 1280 ≤ n) (hhi : n ≤ 1304) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1301 h0
  · exact exists_1302 h0
  · exact exists_1303 h0
  · exact exists_1304 h0
private theorem block_1305_1329 (n : ℕ) (hlo : 1305 ≤ n) (hhi : n ≤ 1329) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1326 h0
  · exact exists_1327 h0
  · exact exists_1328 h0
  · exact exists_1329 h0
private theorem block_1330_1354 (n : ℕ) (hlo : 1330 ≤ n) (hhi : n ≤ 1354) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  interval_cases n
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
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0

private theorem of_range (n : ℕ) (hlo : 1205 ≤ n) (hN : n ≤ 1354) (h0 : ¬ 8 ∣ n) :
    SumSevenCubes n := by
  rcases Nat.lt_or_ge n 1230 with h1230 | h1230
  · exact block_1205_1229 n hlo (Nat.lt_succ_iff.mp h1230) h0
  rcases Nat.lt_or_ge n 1255 with h1255 | h1255
  · exact block_1230_1254 n h1230 (Nat.lt_succ_iff.mp h1255) h0
  rcases Nat.lt_or_ge n 1280 with h1280 | h1280
  · exact block_1255_1279 n h1255 (Nat.lt_succ_iff.mp h1280) h0
  rcases Nat.lt_or_ge n 1305 with h1305 | h1305
  · exact block_1280_1304 n h1280 (Nat.lt_succ_iff.mp h1305) h0
  rcases Nat.lt_or_ge n 1330 with h1330 | h1330
  · exact block_1305_1329 n h1305 (Nat.lt_succ_iff.mp h1330) h0
  exact block_1330_1354 n h1330 hN h0

def H1 : Prop := ∀ n : ℕ, 1204 < n → n ≤ 1354 → ¬ 8 ∣ n → SumSevenCubes n

def H2 : Prop := ∀ n : ℕ, 1354 < n → ¬ 8 ∣ n → SumSevenCubes n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1205 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1354
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a018888_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

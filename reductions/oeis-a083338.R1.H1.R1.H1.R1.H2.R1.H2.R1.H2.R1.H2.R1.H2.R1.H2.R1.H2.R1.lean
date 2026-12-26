import OMAReductions.R_oeis_a083338_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083338.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1353 (cases in [1204, 1353]). -/

namespace OMA.R_oeis_a083338_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1204 (he : Even 1204) (h4 : 1204 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1204 :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 (he : Even 1205) (h4 : 1205 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1205 :=
  absurd h4 (by decide)
private theorem exists_1206 (he : Even 1206) (h4 : 1206 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1206 :=
  absurd h4 (by decide)
private theorem exists_1207 (he : Even 1207) (h4 : 1207 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1207 :=
  absurd h4 (by decide)
private theorem exists_1208 (he : Even 1208) (h4 : 1208 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1208 :=
  ⟨7, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 (he : Even 1209) (h4 : 1209 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1209 :=
  absurd h4 (by decide)
private theorem exists_1210 (he : Even 1210) (h4 : 1210 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1210 :=
  absurd h4 (by decide)
private theorem exists_1211 (he : Even 1211) (h4 : 1211 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1211 :=
  absurd h4 (by decide)
private theorem exists_1212 (he : Even 1212) (h4 : 1212 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1212 :=
  ⟨11, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 (he : Even 1213) (h4 : 1213 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1213 :=
  absurd h4 (by decide)
private theorem exists_1214 (he : Even 1214) (h4 : 1214 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1214 :=
  absurd h4 (by decide)
private theorem exists_1215 (he : Even 1215) (h4 : 1215 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1215 :=
  absurd h4 (by decide)
private theorem exists_1216 (he : Even 1216) (h4 : 1216 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1216 :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 (he : Even 1217) (h4 : 1217 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1217 :=
  absurd h4 (by decide)
private theorem exists_1218 (he : Even 1218) (h4 : 1218 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1218 :=
  absurd h4 (by decide)
private theorem exists_1219 (he : Even 1219) (h4 : 1219 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1219 :=
  absurd h4 (by decide)
private theorem exists_1220 (he : Even 1220) (h4 : 1220 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1220 :=
  ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 (he : Even 1221) (h4 : 1221 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1221 :=
  absurd h4 (by decide)
private theorem exists_1222 (he : Even 1222) (h4 : 1222 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1222 :=
  absurd h4 (by decide)
private theorem exists_1223 (he : Even 1223) (h4 : 1223 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1223 :=
  absurd h4 (by decide)
private theorem exists_1224 (he : Even 1224) (h4 : 1224 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1224 :=
  ⟨7, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 (he : Even 1225) (h4 : 1225 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1225 :=
  absurd h4 (by decide)
private theorem exists_1226 (he : Even 1226) (h4 : 1226 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1226 :=
  absurd h4 (by decide)
private theorem exists_1227 (he : Even 1227) (h4 : 1227 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1227 :=
  absurd h4 (by decide)
private theorem exists_1228 (he : Even 1228) (h4 : 1228 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1228 :=
  ⟨5, 1223, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 (he : Even 1229) (h4 : 1229 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1229 :=
  absurd h4 (by decide)
private theorem exists_1230 (he : Even 1230) (h4 : 1230 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1230 :=
  absurd h4 (by decide)
private theorem exists_1231 (he : Even 1231) (h4 : 1231 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1231 :=
  absurd h4 (by decide)
private theorem exists_1232 (he : Even 1232) (h4 : 1232 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1232 :=
  ⟨3, 1229, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 (he : Even 1233) (h4 : 1233 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1233 :=
  absurd h4 (by decide)
private theorem exists_1234 (he : Even 1234) (h4 : 1234 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1234 :=
  absurd h4 (by decide)
private theorem exists_1235 (he : Even 1235) (h4 : 1235 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1235 :=
  absurd h4 (by decide)
private theorem exists_1236 (he : Even 1236) (h4 : 1236 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1236 :=
  ⟨5, 1231, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (he : Even 1237) (h4 : 1237 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1237 :=
  absurd h4 (by decide)
private theorem exists_1238 (he : Even 1238) (h4 : 1238 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1238 :=
  absurd h4 (by decide)
private theorem exists_1239 (he : Even 1239) (h4 : 1239 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1239 :=
  absurd h4 (by decide)
private theorem exists_1240 (he : Even 1240) (h4 : 1240 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1240 :=
  ⟨3, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (he : Even 1241) (h4 : 1241 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1241 :=
  absurd h4 (by decide)
private theorem exists_1242 (he : Even 1242) (h4 : 1242 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1242 :=
  absurd h4 (by decide)
private theorem exists_1243 (he : Even 1243) (h4 : 1243 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1243 :=
  absurd h4 (by decide)
private theorem exists_1244 (he : Even 1244) (h4 : 1244 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1244 :=
  ⟨7, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (he : Even 1245) (h4 : 1245 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1245 :=
  absurd h4 (by decide)
private theorem exists_1246 (he : Even 1246) (h4 : 1246 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1246 :=
  absurd h4 (by decide)
private theorem exists_1247 (he : Even 1247) (h4 : 1247 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1247 :=
  absurd h4 (by decide)
private theorem exists_1248 (he : Even 1248) (h4 : 1248 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1248 :=
  ⟨11, 1237, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 (he : Even 1249) (h4 : 1249 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1249 :=
  absurd h4 (by decide)
private theorem exists_1250 (he : Even 1250) (h4 : 1250 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1250 :=
  absurd h4 (by decide)
private theorem exists_1251 (he : Even 1251) (h4 : 1251 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1251 :=
  absurd h4 (by decide)
private theorem exists_1252 (he : Even 1252) (h4 : 1252 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1252 :=
  ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (he : Even 1253) (h4 : 1253 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1253 :=
  absurd h4 (by decide)
private theorem exists_1254 (he : Even 1254) (h4 : 1254 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1254 :=
  absurd h4 (by decide)
private theorem exists_1255 (he : Even 1255) (h4 : 1255 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1255 :=
  absurd h4 (by decide)
private theorem exists_1256 (he : Even 1256) (h4 : 1256 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1256 :=
  ⟨7, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (he : Even 1257) (h4 : 1257 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1257 :=
  absurd h4 (by decide)
private theorem exists_1258 (he : Even 1258) (h4 : 1258 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1258 :=
  absurd h4 (by decide)
private theorem exists_1259 (he : Even 1259) (h4 : 1259 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1259 :=
  absurd h4 (by decide)
private theorem exists_1260 (he : Even 1260) (h4 : 1260 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1260 :=
  ⟨11, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 (he : Even 1261) (h4 : 1261 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1261 :=
  absurd h4 (by decide)
private theorem exists_1262 (he : Even 1262) (h4 : 1262 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1262 :=
  absurd h4 (by decide)
private theorem exists_1263 (he : Even 1263) (h4 : 1263 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1263 :=
  absurd h4 (by decide)
private theorem exists_1264 (he : Even 1264) (h4 : 1264 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1264 :=
  ⟨5, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 (he : Even 1265) (h4 : 1265 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1265 :=
  absurd h4 (by decide)
private theorem exists_1266 (he : Even 1266) (h4 : 1266 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1266 :=
  absurd h4 (by decide)
private theorem exists_1267 (he : Even 1267) (h4 : 1267 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1267 :=
  absurd h4 (by decide)
private theorem exists_1268 (he : Even 1268) (h4 : 1268 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1268 :=
  ⟨19, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 (he : Even 1269) (h4 : 1269 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1269 :=
  absurd h4 (by decide)
private theorem exists_1270 (he : Even 1270) (h4 : 1270 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1270 :=
  absurd h4 (by decide)
private theorem exists_1271 (he : Even 1271) (h4 : 1271 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1271 :=
  absurd h4 (by decide)
private theorem exists_1272 (he : Even 1272) (h4 : 1272 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1272 :=
  ⟨13, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (he : Even 1273) (h4 : 1273 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1273 :=
  absurd h4 (by decide)
private theorem exists_1274 (he : Even 1274) (h4 : 1274 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1274 :=
  absurd h4 (by decide)
private theorem exists_1275 (he : Even 1275) (h4 : 1275 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1275 :=
  absurd h4 (by decide)
private theorem exists_1276 (he : Even 1276) (h4 : 1276 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1276 :=
  ⟨17, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (he : Even 1277) (h4 : 1277 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1277 :=
  absurd h4 (by decide)
private theorem exists_1278 (he : Even 1278) (h4 : 1278 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1278 :=
  absurd h4 (by decide)
private theorem exists_1279 (he : Even 1279) (h4 : 1279 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1279 :=
  absurd h4 (by decide)
private theorem exists_1280 (he : Even 1280) (h4 : 1280 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1280 :=
  ⟨3, 1277, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (he : Even 1281) (h4 : 1281 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1281 :=
  absurd h4 (by decide)
private theorem exists_1282 (he : Even 1282) (h4 : 1282 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1282 :=
  absurd h4 (by decide)
private theorem exists_1283 (he : Even 1283) (h4 : 1283 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1283 :=
  absurd h4 (by decide)
private theorem exists_1284 (he : Even 1284) (h4 : 1284 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1284 :=
  ⟨5, 1279, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 (he : Even 1285) (h4 : 1285 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1285 :=
  absurd h4 (by decide)
private theorem exists_1286 (he : Even 1286) (h4 : 1286 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1286 :=
  absurd h4 (by decide)
private theorem exists_1287 (he : Even 1287) (h4 : 1287 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1287 :=
  absurd h4 (by decide)
private theorem exists_1288 (he : Even 1288) (h4 : 1288 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1288 :=
  ⟨5, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 (he : Even 1289) (h4 : 1289 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1289 :=
  absurd h4 (by decide)
private theorem exists_1290 (he : Even 1290) (h4 : 1290 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1290 :=
  absurd h4 (by decide)
private theorem exists_1291 (he : Even 1291) (h4 : 1291 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1291 :=
  absurd h4 (by decide)
private theorem exists_1292 (he : Even 1292) (h4 : 1292 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1292 :=
  ⟨3, 1289, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (he : Even 1293) (h4 : 1293 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1293 :=
  absurd h4 (by decide)
private theorem exists_1294 (he : Even 1294) (h4 : 1294 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1294 :=
  absurd h4 (by decide)
private theorem exists_1295 (he : Even 1295) (h4 : 1295 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1295 :=
  absurd h4 (by decide)
private theorem exists_1296 (he : Even 1296) (h4 : 1296 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1296 :=
  ⟨5, 1291, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (he : Even 1297) (h4 : 1297 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1297 :=
  absurd h4 (by decide)
private theorem exists_1298 (he : Even 1298) (h4 : 1298 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1298 :=
  absurd h4 (by decide)
private theorem exists_1299 (he : Even 1299) (h4 : 1299 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1299 :=
  absurd h4 (by decide)
private theorem exists_1300 (he : Even 1300) (h4 : 1300 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1300 :=
  ⟨3, 1297, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (he : Even 1301) (h4 : 1301 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1301 :=
  absurd h4 (by decide)
private theorem exists_1302 (he : Even 1302) (h4 : 1302 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1302 :=
  absurd h4 (by decide)
private theorem exists_1303 (he : Even 1303) (h4 : 1303 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1303 :=
  absurd h4 (by decide)
private theorem exists_1304 (he : Even 1304) (h4 : 1304 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1304 :=
  ⟨3, 1301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (he : Even 1305) (h4 : 1305 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1305 :=
  absurd h4 (by decide)
private theorem exists_1306 (he : Even 1306) (h4 : 1306 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1306 :=
  absurd h4 (by decide)
private theorem exists_1307 (he : Even 1307) (h4 : 1307 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1307 :=
  absurd h4 (by decide)
private theorem exists_1308 (he : Even 1308) (h4 : 1308 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1308 :=
  ⟨5, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (he : Even 1309) (h4 : 1309 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1309 :=
  absurd h4 (by decide)
private theorem exists_1310 (he : Even 1310) (h4 : 1310 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1310 :=
  absurd h4 (by decide)
private theorem exists_1311 (he : Even 1311) (h4 : 1311 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1311 :=
  absurd h4 (by decide)
private theorem exists_1312 (he : Even 1312) (h4 : 1312 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1312 :=
  ⟨5, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (he : Even 1313) (h4 : 1313 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1313 :=
  absurd h4 (by decide)
private theorem exists_1314 (he : Even 1314) (h4 : 1314 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1314 :=
  absurd h4 (by decide)
private theorem exists_1315 (he : Even 1315) (h4 : 1315 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1315 :=
  absurd h4 (by decide)
private theorem exists_1316 (he : Even 1316) (h4 : 1316 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1316 :=
  ⟨13, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (he : Even 1317) (h4 : 1317 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1317 :=
  absurd h4 (by decide)
private theorem exists_1318 (he : Even 1318) (h4 : 1318 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1318 :=
  absurd h4 (by decide)
private theorem exists_1319 (he : Even 1319) (h4 : 1319 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1319 :=
  absurd h4 (by decide)
private theorem exists_1320 (he : Even 1320) (h4 : 1320 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1320 :=
  ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (he : Even 1321) (h4 : 1321 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1321 :=
  absurd h4 (by decide)
private theorem exists_1322 (he : Even 1322) (h4 : 1322 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1322 :=
  absurd h4 (by decide)
private theorem exists_1323 (he : Even 1323) (h4 : 1323 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1323 :=
  absurd h4 (by decide)
private theorem exists_1324 (he : Even 1324) (h4 : 1324 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1324 :=
  ⟨3, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (he : Even 1325) (h4 : 1325 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1325 :=
  absurd h4 (by decide)
private theorem exists_1326 (he : Even 1326) (h4 : 1326 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1326 :=
  absurd h4 (by decide)
private theorem exists_1327 (he : Even 1327) (h4 : 1327 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1327 :=
  absurd h4 (by decide)
private theorem exists_1328 (he : Even 1328) (h4 : 1328 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1328 :=
  ⟨7, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (he : Even 1329) (h4 : 1329 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1329 :=
  absurd h4 (by decide)
private theorem exists_1330 (he : Even 1330) (h4 : 1330 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1330 :=
  absurd h4 (by decide)
private theorem exists_1331 (he : Even 1331) (h4 : 1331 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1331 :=
  absurd h4 (by decide)
private theorem exists_1332 (he : Even 1332) (h4 : 1332 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1332 :=
  ⟨5, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (he : Even 1333) (h4 : 1333 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1333 :=
  absurd h4 (by decide)
private theorem exists_1334 (he : Even 1334) (h4 : 1334 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1334 :=
  absurd h4 (by decide)
private theorem exists_1335 (he : Even 1335) (h4 : 1335 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1335 :=
  absurd h4 (by decide)
private theorem exists_1336 (he : Even 1336) (h4 : 1336 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1336 :=
  ⟨17, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (he : Even 1337) (h4 : 1337 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1337 :=
  absurd h4 (by decide)
private theorem exists_1338 (he : Even 1338) (h4 : 1338 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1338 :=
  absurd h4 (by decide)
private theorem exists_1339 (he : Even 1339) (h4 : 1339 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1339 :=
  absurd h4 (by decide)
private theorem exists_1340 (he : Even 1340) (h4 : 1340 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1340 :=
  ⟨13, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 (he : Even 1341) (h4 : 1341 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1341 :=
  absurd h4 (by decide)
private theorem exists_1342 (he : Even 1342) (h4 : 1342 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1342 :=
  absurd h4 (by decide)
private theorem exists_1343 (he : Even 1343) (h4 : 1343 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1343 :=
  absurd h4 (by decide)
private theorem exists_1344 (he : Even 1344) (h4 : 1344 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1344 :=
  ⟨17, 1327, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (he : Even 1345) (h4 : 1345 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1345 :=
  absurd h4 (by decide)
private theorem exists_1346 (he : Even 1346) (h4 : 1346 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1346 :=
  absurd h4 (by decide)
private theorem exists_1347 (he : Even 1347) (h4 : 1347 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1347 :=
  absurd h4 (by decide)
private theorem exists_1348 (he : Even 1348) (h4 : 1348 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1348 :=
  ⟨29, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 (he : Even 1349) (h4 : 1349 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1349 :=
  absurd h4 (by decide)
private theorem exists_1350 (he : Even 1350) (h4 : 1350 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1350 :=
  absurd h4 (by decide)
private theorem exists_1351 (he : Even 1351) (h4 : 1351 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1351 :=
  absurd h4 (by decide)
private theorem exists_1352 (he : Even 1352) (h4 : 1352 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1352 :=
  ⟨31, 1321, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 (he : Even 1353) (h4 : 1353 % 4 = 0) : ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1353 :=
  absurd h4 (by decide)

private theorem block_1204_1228 (n : ℕ) (hlo : 1204 ≤ n) (hhi : n ≤ 1228) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1204 h0 h1
  · exact exists_1205 h0 h1
  · exact exists_1206 h0 h1
  · exact exists_1207 h0 h1
  · exact exists_1208 h0 h1
  · exact exists_1209 h0 h1
  · exact exists_1210 h0 h1
  · exact exists_1211 h0 h1
  · exact exists_1212 h0 h1
  · exact exists_1213 h0 h1
  · exact exists_1214 h0 h1
  · exact exists_1215 h0 h1
  · exact exists_1216 h0 h1
  · exact exists_1217 h0 h1
  · exact exists_1218 h0 h1
  · exact exists_1219 h0 h1
  · exact exists_1220 h0 h1
  · exact exists_1221 h0 h1
  · exact exists_1222 h0 h1
  · exact exists_1223 h0 h1
  · exact exists_1224 h0 h1
  · exact exists_1225 h0 h1
  · exact exists_1226 h0 h1
  · exact exists_1227 h0 h1
  · exact exists_1228 h0 h1
private theorem block_1229_1253 (n : ℕ) (hlo : 1229 ≤ n) (hhi : n ≤ 1253) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1229 h0 h1
  · exact exists_1230 h0 h1
  · exact exists_1231 h0 h1
  · exact exists_1232 h0 h1
  · exact exists_1233 h0 h1
  · exact exists_1234 h0 h1
  · exact exists_1235 h0 h1
  · exact exists_1236 h0 h1
  · exact exists_1237 h0 h1
  · exact exists_1238 h0 h1
  · exact exists_1239 h0 h1
  · exact exists_1240 h0 h1
  · exact exists_1241 h0 h1
  · exact exists_1242 h0 h1
  · exact exists_1243 h0 h1
  · exact exists_1244 h0 h1
  · exact exists_1245 h0 h1
  · exact exists_1246 h0 h1
  · exact exists_1247 h0 h1
  · exact exists_1248 h0 h1
  · exact exists_1249 h0 h1
  · exact exists_1250 h0 h1
  · exact exists_1251 h0 h1
  · exact exists_1252 h0 h1
  · exact exists_1253 h0 h1
private theorem block_1254_1278 (n : ℕ) (hlo : 1254 ≤ n) (hhi : n ≤ 1278) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1254 h0 h1
  · exact exists_1255 h0 h1
  · exact exists_1256 h0 h1
  · exact exists_1257 h0 h1
  · exact exists_1258 h0 h1
  · exact exists_1259 h0 h1
  · exact exists_1260 h0 h1
  · exact exists_1261 h0 h1
  · exact exists_1262 h0 h1
  · exact exists_1263 h0 h1
  · exact exists_1264 h0 h1
  · exact exists_1265 h0 h1
  · exact exists_1266 h0 h1
  · exact exists_1267 h0 h1
  · exact exists_1268 h0 h1
  · exact exists_1269 h0 h1
  · exact exists_1270 h0 h1
  · exact exists_1271 h0 h1
  · exact exists_1272 h0 h1
  · exact exists_1273 h0 h1
  · exact exists_1274 h0 h1
  · exact exists_1275 h0 h1
  · exact exists_1276 h0 h1
  · exact exists_1277 h0 h1
  · exact exists_1278 h0 h1
private theorem block_1279_1303 (n : ℕ) (hlo : 1279 ≤ n) (hhi : n ≤ 1303) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1279 h0 h1
  · exact exists_1280 h0 h1
  · exact exists_1281 h0 h1
  · exact exists_1282 h0 h1
  · exact exists_1283 h0 h1
  · exact exists_1284 h0 h1
  · exact exists_1285 h0 h1
  · exact exists_1286 h0 h1
  · exact exists_1287 h0 h1
  · exact exists_1288 h0 h1
  · exact exists_1289 h0 h1
  · exact exists_1290 h0 h1
  · exact exists_1291 h0 h1
  · exact exists_1292 h0 h1
  · exact exists_1293 h0 h1
  · exact exists_1294 h0 h1
  · exact exists_1295 h0 h1
  · exact exists_1296 h0 h1
  · exact exists_1297 h0 h1
  · exact exists_1298 h0 h1
  · exact exists_1299 h0 h1
  · exact exists_1300 h0 h1
  · exact exists_1301 h0 h1
  · exact exists_1302 h0 h1
  · exact exists_1303 h0 h1
private theorem block_1304_1328 (n : ℕ) (hlo : 1304 ≤ n) (hhi : n ≤ 1328) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1304 h0 h1
  · exact exists_1305 h0 h1
  · exact exists_1306 h0 h1
  · exact exists_1307 h0 h1
  · exact exists_1308 h0 h1
  · exact exists_1309 h0 h1
  · exact exists_1310 h0 h1
  · exact exists_1311 h0 h1
  · exact exists_1312 h0 h1
  · exact exists_1313 h0 h1
  · exact exists_1314 h0 h1
  · exact exists_1315 h0 h1
  · exact exists_1316 h0 h1
  · exact exists_1317 h0 h1
  · exact exists_1318 h0 h1
  · exact exists_1319 h0 h1
  · exact exists_1320 h0 h1
  · exact exists_1321 h0 h1
  · exact exists_1322 h0 h1
  · exact exists_1323 h0 h1
  · exact exists_1324 h0 h1
  · exact exists_1325 h0 h1
  · exact exists_1326 h0 h1
  · exact exists_1327 h0 h1
  · exact exists_1328 h0 h1
private theorem block_1329_1353 (n : ℕ) (hlo : 1329 ≤ n) (hhi : n ≤ 1353) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  interval_cases n
  · exact exists_1329 h0 h1
  · exact exists_1330 h0 h1
  · exact exists_1331 h0 h1
  · exact exists_1332 h0 h1
  · exact exists_1333 h0 h1
  · exact exists_1334 h0 h1
  · exact exists_1335 h0 h1
  · exact exists_1336 h0 h1
  · exact exists_1337 h0 h1
  · exact exists_1338 h0 h1
  · exact exists_1339 h0 h1
  · exact exists_1340 h0 h1
  · exact exists_1341 h0 h1
  · exact exists_1342 h0 h1
  · exact exists_1343 h0 h1
  · exact exists_1344 h0 h1
  · exact exists_1345 h0 h1
  · exact exists_1346 h0 h1
  · exact exists_1347 h0 h1
  · exact exists_1348 h0 h1
  · exact exists_1349 h0 h1
  · exact exists_1350 h0 h1
  · exact exists_1351 h0 h1
  · exact exists_1352 h0 h1
  · exact exists_1353 h0 h1

private theorem of_range (n : ℕ) (hlo : 1204 ≤ n) (hN : n ≤ 1353) (h0 : Even n) (h1 : n % 4 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  rcases Nat.lt_or_ge n 1229 with h1229 | h1229
  · exact block_1204_1228 n hlo (Nat.lt_succ_iff.mp h1229) h0 h1
  rcases Nat.lt_or_ge n 1254 with h1254 | h1254
  · exact block_1229_1253 n h1229 (Nat.lt_succ_iff.mp h1254) h0 h1
  rcases Nat.lt_or_ge n 1279 with h1279 | h1279
  · exact block_1254_1278 n h1254 (Nat.lt_succ_iff.mp h1279) h0 h1
  rcases Nat.lt_or_ge n 1304 with h1304 | h1304
  · exact block_1279_1303 n h1279 (Nat.lt_succ_iff.mp h1304) h0 h1
  rcases Nat.lt_or_ge n 1329 with h1329 | h1329
  · exact block_1304_1328 n h1304 (Nat.lt_succ_iff.mp h1329) h0 h1
  exact block_1329_1353 n h1329 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1203 < n → n ≤ 1353 → Even n → n % 4 = 0 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop := ∀ n : ℕ, 1353 < n → Even n → n % 4 = 0 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1204 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a083338_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1353
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a083338_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1400 (cases in [1251, 1400]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1251 (hd : (¬ 3 ∣ 1251)) : ∃ q : ℕ, q.Prime ∧ (2 * 1251 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1252 (hd : (¬ 3 ∣ 1252)) : ∃ q : ℕ, q.Prime ∧ (2 * 1252 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1253 (hd : (¬ 3 ∣ 1253)) : ∃ q : ℕ, q.Prime ∧ (2 * 1253 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1254 (hd : (¬ 3 ∣ 1254)) : ∃ q : ℕ, q.Prime ∧ (2 * 1254 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1255 (hd : (¬ 3 ∣ 1255)) : ∃ q : ℕ, q.Prime ∧ (2 * 1255 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1256 (hd : (¬ 3 ∣ 1256)) : ∃ q : ℕ, q.Prime ∧ (2 * 1256 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1257 (hd : (¬ 3 ∣ 1257)) : ∃ q : ℕ, q.Prime ∧ (2 * 1257 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1258 (hd : (¬ 3 ∣ 1258)) : ∃ q : ℕ, q.Prime ∧ (2 * 1258 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1259 (hd : (¬ 3 ∣ 1259)) : ∃ q : ℕ, q.Prime ∧ (2 * 1259 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1260 (hd : (¬ 3 ∣ 1260)) : ∃ q : ℕ, q.Prime ∧ (2 * 1260 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1261 (hd : (¬ 3 ∣ 1261)) : ∃ q : ℕ, q.Prime ∧ (2 * 1261 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1262 (hd : (¬ 3 ∣ 1262)) : ∃ q : ℕ, q.Prime ∧ (2 * 1262 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1263 (hd : (¬ 3 ∣ 1263)) : ∃ q : ℕ, q.Prime ∧ (2 * 1263 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1264 (hd : (¬ 3 ∣ 1264)) : ∃ q : ℕ, q.Prime ∧ (2 * 1264 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1265 (hd : (¬ 3 ∣ 1265)) : ∃ q : ℕ, q.Prime ∧ (2 * 1265 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1266 (hd : (¬ 3 ∣ 1266)) : ∃ q : ℕ, q.Prime ∧ (2 * 1266 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1267 (hd : (¬ 3 ∣ 1267)) : ∃ q : ℕ, q.Prime ∧ (2 * 1267 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1268 (hd : (¬ 3 ∣ 1268)) : ∃ q : ℕ, q.Prime ∧ (2 * 1268 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1269 (hd : (¬ 3 ∣ 1269)) : ∃ q : ℕ, q.Prime ∧ (2 * 1269 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1270 (hd : (¬ 3 ∣ 1270)) : ∃ q : ℕ, q.Prime ∧ (2 * 1270 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1271 (hd : (¬ 3 ∣ 1271)) : ∃ q : ℕ, q.Prime ∧ (2 * 1271 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1272 (hd : (¬ 3 ∣ 1272)) : ∃ q : ℕ, q.Prime ∧ (2 * 1272 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1273 (hd : (¬ 3 ∣ 1273)) : ∃ q : ℕ, q.Prime ∧ (2 * 1273 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1274 (hd : (¬ 3 ∣ 1274)) : ∃ q : ℕ, q.Prime ∧ (2 * 1274 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1275 (hd : (¬ 3 ∣ 1275)) : ∃ q : ℕ, q.Prime ∧ (2 * 1275 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1276 (hd : (¬ 3 ∣ 1276)) : ∃ q : ℕ, q.Prime ∧ (2 * 1276 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1277 (hd : (¬ 3 ∣ 1277)) : ∃ q : ℕ, q.Prime ∧ (2 * 1277 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1278 (hd : (¬ 3 ∣ 1278)) : ∃ q : ℕ, q.Prime ∧ (2 * 1278 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1279 (hd : (¬ 3 ∣ 1279)) : ∃ q : ℕ, q.Prime ∧ (2 * 1279 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1280 (hd : (¬ 3 ∣ 1280)) : ∃ q : ℕ, q.Prime ∧ (2 * 1280 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1281 (hd : (¬ 3 ∣ 1281)) : ∃ q : ℕ, q.Prime ∧ (2 * 1281 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1282 (hd : (¬ 3 ∣ 1282)) : ∃ q : ℕ, q.Prime ∧ (2 * 1282 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1283 (hd : (¬ 3 ∣ 1283)) : ∃ q : ℕ, q.Prime ∧ (2 * 1283 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1284 (hd : (¬ 3 ∣ 1284)) : ∃ q : ℕ, q.Prime ∧ (2 * 1284 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1285 (hd : (¬ 3 ∣ 1285)) : ∃ q : ℕ, q.Prime ∧ (2 * 1285 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1286 (hd : (¬ 3 ∣ 1286)) : ∃ q : ℕ, q.Prime ∧ (2 * 1286 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1287 (hd : (¬ 3 ∣ 1287)) : ∃ q : ℕ, q.Prime ∧ (2 * 1287 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1288 (hd : (¬ 3 ∣ 1288)) : ∃ q : ℕ, q.Prime ∧ (2 * 1288 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1289 (hd : (¬ 3 ∣ 1289)) : ∃ q : ℕ, q.Prime ∧ (2 * 1289 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1290 (hd : (¬ 3 ∣ 1290)) : ∃ q : ℕ, q.Prime ∧ (2 * 1290 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1291 (hd : (¬ 3 ∣ 1291)) : ∃ q : ℕ, q.Prime ∧ (2 * 1291 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1292 (hd : (¬ 3 ∣ 1292)) : ∃ q : ℕ, q.Prime ∧ (2 * 1292 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1293 (hd : (¬ 3 ∣ 1293)) : ∃ q : ℕ, q.Prime ∧ (2 * 1293 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1294 (hd : (¬ 3 ∣ 1294)) : ∃ q : ℕ, q.Prime ∧ (2 * 1294 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1295 (hd : (¬ 3 ∣ 1295)) : ∃ q : ℕ, q.Prime ∧ (2 * 1295 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1296 (hd : (¬ 3 ∣ 1296)) : ∃ q : ℕ, q.Prime ∧ (2 * 1296 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1297 (hd : (¬ 3 ∣ 1297)) : ∃ q : ℕ, q.Prime ∧ (2 * 1297 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1298 (hd : (¬ 3 ∣ 1298)) : ∃ q : ℕ, q.Prime ∧ (2 * 1298 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1299 (hd : (¬ 3 ∣ 1299)) : ∃ q : ℕ, q.Prime ∧ (2 * 1299 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1300 (hd : (¬ 3 ∣ 1300)) : ∃ q : ℕ, q.Prime ∧ (2 * 1300 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1301 (hd : (¬ 3 ∣ 1301)) : ∃ q : ℕ, q.Prime ∧ (2 * 1301 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1302 (hd : (¬ 3 ∣ 1302)) : ∃ q : ℕ, q.Prime ∧ (2 * 1302 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1303 (hd : (¬ 3 ∣ 1303)) : ∃ q : ℕ, q.Prime ∧ (2 * 1303 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1304 (hd : (¬ 3 ∣ 1304)) : ∃ q : ℕ, q.Prime ∧ (2 * 1304 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1305 (hd : (¬ 3 ∣ 1305)) : ∃ q : ℕ, q.Prime ∧ (2 * 1305 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1306 (hd : (¬ 3 ∣ 1306)) : ∃ q : ℕ, q.Prime ∧ (2 * 1306 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1307 (hd : (¬ 3 ∣ 1307)) : ∃ q : ℕ, q.Prime ∧ (2 * 1307 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1308 (hd : (¬ 3 ∣ 1308)) : ∃ q : ℕ, q.Prime ∧ (2 * 1308 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1309 (hd : (¬ 3 ∣ 1309)) : ∃ q : ℕ, q.Prime ∧ (2 * 1309 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1310 (hd : (¬ 3 ∣ 1310)) : ∃ q : ℕ, q.Prime ∧ (2 * 1310 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1311 (hd : (¬ 3 ∣ 1311)) : ∃ q : ℕ, q.Prime ∧ (2 * 1311 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1312 (hd : (¬ 3 ∣ 1312)) : ∃ q : ℕ, q.Prime ∧ (2 * 1312 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1313 (hd : (¬ 3 ∣ 1313)) : ∃ q : ℕ, q.Prime ∧ (2 * 1313 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1314 (hd : (¬ 3 ∣ 1314)) : ∃ q : ℕ, q.Prime ∧ (2 * 1314 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1315 (hd : (¬ 3 ∣ 1315)) : ∃ q : ℕ, q.Prime ∧ (2 * 1315 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1316 (hd : (¬ 3 ∣ 1316)) : ∃ q : ℕ, q.Prime ∧ (2 * 1316 - q * 9).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1317 (hd : (¬ 3 ∣ 1317)) : ∃ q : ℕ, q.Prime ∧ (2 * 1317 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1318 (hd : (¬ 3 ∣ 1318)) : ∃ q : ℕ, q.Prime ∧ (2 * 1318 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1319 (hd : (¬ 3 ∣ 1319)) : ∃ q : ℕ, q.Prime ∧ (2 * 1319 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1320 (hd : (¬ 3 ∣ 1320)) : ∃ q : ℕ, q.Prime ∧ (2 * 1320 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1321 (hd : (¬ 3 ∣ 1321)) : ∃ q : ℕ, q.Prime ∧ (2 * 1321 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1322 (hd : (¬ 3 ∣ 1322)) : ∃ q : ℕ, q.Prime ∧ (2 * 1322 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1323 (hd : (¬ 3 ∣ 1323)) : ∃ q : ℕ, q.Prime ∧ (2 * 1323 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1324 (hd : (¬ 3 ∣ 1324)) : ∃ q : ℕ, q.Prime ∧ (2 * 1324 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1325 (hd : (¬ 3 ∣ 1325)) : ∃ q : ℕ, q.Prime ∧ (2 * 1325 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1326 (hd : (¬ 3 ∣ 1326)) : ∃ q : ℕ, q.Prime ∧ (2 * 1326 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1327 (hd : (¬ 3 ∣ 1327)) : ∃ q : ℕ, q.Prime ∧ (2 * 1327 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1328 (hd : (¬ 3 ∣ 1328)) : ∃ q : ℕ, q.Prime ∧ (2 * 1328 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1329 (hd : (¬ 3 ∣ 1329)) : ∃ q : ℕ, q.Prime ∧ (2 * 1329 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1330 (hd : (¬ 3 ∣ 1330)) : ∃ q : ℕ, q.Prime ∧ (2 * 1330 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1331 (hd : (¬ 3 ∣ 1331)) : ∃ q : ℕ, q.Prime ∧ (2 * 1331 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1332 (hd : (¬ 3 ∣ 1332)) : ∃ q : ℕ, q.Prime ∧ (2 * 1332 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1333 (hd : (¬ 3 ∣ 1333)) : ∃ q : ℕ, q.Prime ∧ (2 * 1333 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1334 (hd : (¬ 3 ∣ 1334)) : ∃ q : ℕ, q.Prime ∧ (2 * 1334 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1335 (hd : (¬ 3 ∣ 1335)) : ∃ q : ℕ, q.Prime ∧ (2 * 1335 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1336 (hd : (¬ 3 ∣ 1336)) : ∃ q : ℕ, q.Prime ∧ (2 * 1336 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1337 (hd : (¬ 3 ∣ 1337)) : ∃ q : ℕ, q.Prime ∧ (2 * 1337 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1338 (hd : (¬ 3 ∣ 1338)) : ∃ q : ℕ, q.Prime ∧ (2 * 1338 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1339 (hd : (¬ 3 ∣ 1339)) : ∃ q : ℕ, q.Prime ∧ (2 * 1339 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1340 (hd : (¬ 3 ∣ 1340)) : ∃ q : ℕ, q.Prime ∧ (2 * 1340 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1341 (hd : (¬ 3 ∣ 1341)) : ∃ q : ℕ, q.Prime ∧ (2 * 1341 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1342 (hd : (¬ 3 ∣ 1342)) : ∃ q : ℕ, q.Prime ∧ (2 * 1342 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1343 (hd : (¬ 3 ∣ 1343)) : ∃ q : ℕ, q.Prime ∧ (2 * 1343 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1344 (hd : (¬ 3 ∣ 1344)) : ∃ q : ℕ, q.Prime ∧ (2 * 1344 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1345 (hd : (¬ 3 ∣ 1345)) : ∃ q : ℕ, q.Prime ∧ (2 * 1345 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1346 (hd : (¬ 3 ∣ 1346)) : ∃ q : ℕ, q.Prime ∧ (2 * 1346 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1347 (hd : (¬ 3 ∣ 1347)) : ∃ q : ℕ, q.Prime ∧ (2 * 1347 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1348 (hd : (¬ 3 ∣ 1348)) : ∃ q : ℕ, q.Prime ∧ (2 * 1348 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1349 (hd : (¬ 3 ∣ 1349)) : ∃ q : ℕ, q.Prime ∧ (2 * 1349 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1350 (hd : (¬ 3 ∣ 1350)) : ∃ q : ℕ, q.Prime ∧ (2 * 1350 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1351 (hd : (¬ 3 ∣ 1351)) : ∃ q : ℕ, q.Prime ∧ (2 * 1351 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1352 (hd : (¬ 3 ∣ 1352)) : ∃ q : ℕ, q.Prime ∧ (2 * 1352 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1353 (hd : (¬ 3 ∣ 1353)) : ∃ q : ℕ, q.Prime ∧ (2 * 1353 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1354 (hd : (¬ 3 ∣ 1354)) : ∃ q : ℕ, q.Prime ∧ (2 * 1354 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1355 (hd : (¬ 3 ∣ 1355)) : ∃ q : ℕ, q.Prime ∧ (2 * 1355 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1356 (hd : (¬ 3 ∣ 1356)) : ∃ q : ℕ, q.Prime ∧ (2 * 1356 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1357 (hd : (¬ 3 ∣ 1357)) : ∃ q : ℕ, q.Prime ∧ (2 * 1357 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1358 (hd : (¬ 3 ∣ 1358)) : ∃ q : ℕ, q.Prime ∧ (2 * 1358 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1359 (hd : (¬ 3 ∣ 1359)) : ∃ q : ℕ, q.Prime ∧ (2 * 1359 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1360 (hd : (¬ 3 ∣ 1360)) : ∃ q : ℕ, q.Prime ∧ (2 * 1360 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1361 (hd : (¬ 3 ∣ 1361)) : ∃ q : ℕ, q.Prime ∧ (2 * 1361 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1362 (hd : (¬ 3 ∣ 1362)) : ∃ q : ℕ, q.Prime ∧ (2 * 1362 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1363 (hd : (¬ 3 ∣ 1363)) : ∃ q : ℕ, q.Prime ∧ (2 * 1363 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1364 (hd : (¬ 3 ∣ 1364)) : ∃ q : ℕ, q.Prime ∧ (2 * 1364 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1365 (hd : (¬ 3 ∣ 1365)) : ∃ q : ℕ, q.Prime ∧ (2 * 1365 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1366 (hd : (¬ 3 ∣ 1366)) : ∃ q : ℕ, q.Prime ∧ (2 * 1366 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1367 (hd : (¬ 3 ∣ 1367)) : ∃ q : ℕ, q.Prime ∧ (2 * 1367 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1368 (hd : (¬ 3 ∣ 1368)) : ∃ q : ℕ, q.Prime ∧ (2 * 1368 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1369 (hd : (¬ 3 ∣ 1369)) : ∃ q : ℕ, q.Prime ∧ (2 * 1369 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1370 (hd : (¬ 3 ∣ 1370)) : ∃ q : ℕ, q.Prime ∧ (2 * 1370 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1371 (hd : (¬ 3 ∣ 1371)) : ∃ q : ℕ, q.Prime ∧ (2 * 1371 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1372 (hd : (¬ 3 ∣ 1372)) : ∃ q : ℕ, q.Prime ∧ (2 * 1372 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1373 (hd : (¬ 3 ∣ 1373)) : ∃ q : ℕ, q.Prime ∧ (2 * 1373 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1374 (hd : (¬ 3 ∣ 1374)) : ∃ q : ℕ, q.Prime ∧ (2 * 1374 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1375 (hd : (¬ 3 ∣ 1375)) : ∃ q : ℕ, q.Prime ∧ (2 * 1375 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1376 (hd : (¬ 3 ∣ 1376)) : ∃ q : ℕ, q.Prime ∧ (2 * 1376 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1377 (hd : (¬ 3 ∣ 1377)) : ∃ q : ℕ, q.Prime ∧ (2 * 1377 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1378 (hd : (¬ 3 ∣ 1378)) : ∃ q : ℕ, q.Prime ∧ (2 * 1378 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1379 (hd : (¬ 3 ∣ 1379)) : ∃ q : ℕ, q.Prime ∧ (2 * 1379 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1380 (hd : (¬ 3 ∣ 1380)) : ∃ q : ℕ, q.Prime ∧ (2 * 1380 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1381 (hd : (¬ 3 ∣ 1381)) : ∃ q : ℕ, q.Prime ∧ (2 * 1381 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1382 (hd : (¬ 3 ∣ 1382)) : ∃ q : ℕ, q.Prime ∧ (2 * 1382 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1383 (hd : (¬ 3 ∣ 1383)) : ∃ q : ℕ, q.Prime ∧ (2 * 1383 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1384 (hd : (¬ 3 ∣ 1384)) : ∃ q : ℕ, q.Prime ∧ (2 * 1384 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1385 (hd : (¬ 3 ∣ 1385)) : ∃ q : ℕ, q.Prime ∧ (2 * 1385 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1386 (hd : (¬ 3 ∣ 1386)) : ∃ q : ℕ, q.Prime ∧ (2 * 1386 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1387 (hd : (¬ 3 ∣ 1387)) : ∃ q : ℕ, q.Prime ∧ (2 * 1387 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1388 (hd : (¬ 3 ∣ 1388)) : ∃ q : ℕ, q.Prime ∧ (2 * 1388 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1389 (hd : (¬ 3 ∣ 1389)) : ∃ q : ℕ, q.Prime ∧ (2 * 1389 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1390 (hd : (¬ 3 ∣ 1390)) : ∃ q : ℕ, q.Prime ∧ (2 * 1390 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1391 (hd : (¬ 3 ∣ 1391)) : ∃ q : ℕ, q.Prime ∧ (2 * 1391 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1392 (hd : (¬ 3 ∣ 1392)) : ∃ q : ℕ, q.Prime ∧ (2 * 1392 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1393 (hd : (¬ 3 ∣ 1393)) : ∃ q : ℕ, q.Prime ∧ (2 * 1393 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1394 (hd : (¬ 3 ∣ 1394)) : ∃ q : ℕ, q.Prime ∧ (2 * 1394 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1395 (hd : (¬ 3 ∣ 1395)) : ∃ q : ℕ, q.Prime ∧ (2 * 1395 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1396 (hd : (¬ 3 ∣ 1396)) : ∃ q : ℕ, q.Prime ∧ (2 * 1396 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1397 (hd : (¬ 3 ∣ 1397)) : ∃ q : ℕ, q.Prime ∧ (2 * 1397 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1398 (hd : (¬ 3 ∣ 1398)) : ∃ q : ℕ, q.Prime ∧ (2 * 1398 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1399 (hd : (¬ 3 ∣ 1399)) : ∃ q : ℕ, q.Prime ∧ (2 * 1399 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1400 (hd : (¬ 3 ∣ 1400)) : ∃ q : ℕ, q.Prime ∧ (2 * 1400 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩

private theorem block_1251_1275 (m : ℕ) (hlo : 1251 ≤ m) (hhi : m ≤ 1275) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1276_1300 (m : ℕ) (hlo : 1276 ≤ m) (hhi : m ≤ 1300) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1301_1325 (m : ℕ) (hlo : 1301 ≤ m) (hhi : m ≤ 1325) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1326_1350 (m : ℕ) (hlo : 1326 ≤ m) (hhi : m ≤ 1350) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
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
private theorem block_1351_1375 (m : ℕ) (hlo : 1351 ≤ m) (hhi : m ≤ 1375) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1351 h0
  · exact exists_1352 h0
  · exact exists_1353 h0
  · exact exists_1354 h0
  · exact exists_1355 h0
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
  · exact exists_1360 h0
  · exact exists_1361 h0
  · exact exists_1362 h0
  · exact exists_1363 h0
  · exact exists_1364 h0
  · exact exists_1365 h0
  · exact exists_1366 h0
  · exact exists_1367 h0
  · exact exists_1368 h0
  · exact exists_1369 h0
  · exact exists_1370 h0
  · exact exists_1371 h0
  · exact exists_1372 h0
  · exact exists_1373 h0
  · exact exists_1374 h0
  · exact exists_1375 h0
private theorem block_1376_1400 (m : ℕ) (hlo : 1376 ≤ m) (hhi : m ≤ 1400) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0

private theorem of_range (m : ℕ) (hlo : 1251 ≤ m) (hN : m ≤ 1400) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 1276 with h1276 | h1276
  · exact block_1251_1275 m hlo (Nat.lt_succ_iff.mp h1276) h0
  rcases Nat.lt_or_ge m 1301 with h1301 | h1301
  · exact block_1276_1300 m h1276 (Nat.lt_succ_iff.mp h1301) h0
  rcases Nat.lt_or_ge m 1326 with h1326 | h1326
  · exact block_1301_1325 m h1301 (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge m 1351 with h1351 | h1351
  · exact block_1326_1350 m h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge m 1376 with h1376 | h1376
  · exact block_1351_1375 m h1351 (Nat.lt_succ_iff.mp h1376) h0
  exact block_1376_1400 m h1376 hN h0

def H1 : Prop := ∀ m : ℕ, 1250 < m → m ≤ 1400 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 1400 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1251 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1400
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

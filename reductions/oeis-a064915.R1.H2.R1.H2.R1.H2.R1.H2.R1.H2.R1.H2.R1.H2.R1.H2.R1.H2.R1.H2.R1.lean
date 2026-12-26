import OMAReductions.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1430 (cases in [1281, 1430]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1281 (hd : (¬ 5 ∣ 1281)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1281 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1282 (hd : (¬ 5 ∣ 1282)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1282 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1283 (hd : (¬ 5 ∣ 1283)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1283 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1284 (hd : (¬ 5 ∣ 1284)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1284 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1285 (hd : (¬ 5 ∣ 1285)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1285 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1286 (hd : (¬ 5 ∣ 1286)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1286 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1287 (hd : (¬ 5 ∣ 1287)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1287 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1288 (hd : (¬ 5 ∣ 1288)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1288 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1289 (hd : (¬ 5 ∣ 1289)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1289 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1290 (hd : (¬ 5 ∣ 1290)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1290 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1291 (hd : (¬ 5 ∣ 1291)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1291 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1292 (hd : (¬ 5 ∣ 1292)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1292 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1293 (hd : (¬ 5 ∣ 1293)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1293 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1294 (hd : (¬ 5 ∣ 1294)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1294 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1295 (hd : (¬ 5 ∣ 1295)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1295 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1296 (hd : (¬ 5 ∣ 1296)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1296 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1297 (hd : (¬ 5 ∣ 1297)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1297 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1298 (hd : (¬ 5 ∣ 1298)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1298 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1299 (hd : (¬ 5 ∣ 1299)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1299 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1300 (hd : (¬ 5 ∣ 1300)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1300 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1301 (hd : (¬ 5 ∣ 1301)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1301 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1302 (hd : (¬ 5 ∣ 1302)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1302 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1303 (hd : (¬ 5 ∣ 1303)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1303 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1304 (hd : (¬ 5 ∣ 1304)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1304 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1305 (hd : (¬ 5 ∣ 1305)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1305 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1306 (hd : (¬ 5 ∣ 1306)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1306 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1307 (hd : (¬ 5 ∣ 1307)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1307 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1308 (hd : (¬ 5 ∣ 1308)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1308 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1309 (hd : (¬ 5 ∣ 1309)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1309 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1310 (hd : (¬ 5 ∣ 1310)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1310 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1311 (hd : (¬ 5 ∣ 1311)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1311 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1312 (hd : (¬ 5 ∣ 1312)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1312 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1313 (hd : (¬ 5 ∣ 1313)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1313 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1314 (hd : (¬ 5 ∣ 1314)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1314 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1315 (hd : (¬ 5 ∣ 1315)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1315 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1316 (hd : (¬ 5 ∣ 1316)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1316 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1317 (hd : (¬ 5 ∣ 1317)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1317 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1318 (hd : (¬ 5 ∣ 1318)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1318 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1319 (hd : (¬ 5 ∣ 1319)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1319 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1320 (hd : (¬ 5 ∣ 1320)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1320 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1321 (hd : (¬ 5 ∣ 1321)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1321 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1322 (hd : (¬ 5 ∣ 1322)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1322 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1323 (hd : (¬ 5 ∣ 1323)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1323 - q * 25).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1324 (hd : (¬ 5 ∣ 1324)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1324 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1325 (hd : (¬ 5 ∣ 1325)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1325 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1326 (hd : (¬ 5 ∣ 1326)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1326 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1327 (hd : (¬ 5 ∣ 1327)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1327 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1328 (hd : (¬ 5 ∣ 1328)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1328 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1329 (hd : (¬ 5 ∣ 1329)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1329 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1330 (hd : (¬ 5 ∣ 1330)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1330 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1331 (hd : (¬ 5 ∣ 1331)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1331 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1332 (hd : (¬ 5 ∣ 1332)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1332 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1333 (hd : (¬ 5 ∣ 1333)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1333 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1334 (hd : (¬ 5 ∣ 1334)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1334 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1335 (hd : (¬ 5 ∣ 1335)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1335 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1336 (hd : (¬ 5 ∣ 1336)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1336 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1337 (hd : (¬ 5 ∣ 1337)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1337 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1338 (hd : (¬ 5 ∣ 1338)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1338 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1339 (hd : (¬ 5 ∣ 1339)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1339 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1340 (hd : (¬ 5 ∣ 1340)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1340 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1341 (hd : (¬ 5 ∣ 1341)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1341 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1342 (hd : (¬ 5 ∣ 1342)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1342 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1343 (hd : (¬ 5 ∣ 1343)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1343 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1344 (hd : (¬ 5 ∣ 1344)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1344 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1345 (hd : (¬ 5 ∣ 1345)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1345 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1346 (hd : (¬ 5 ∣ 1346)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1346 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1347 (hd : (¬ 5 ∣ 1347)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1347 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1348 (hd : (¬ 5 ∣ 1348)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1348 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1349 (hd : (¬ 5 ∣ 1349)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1349 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1350 (hd : (¬ 5 ∣ 1350)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1350 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1351 (hd : (¬ 5 ∣ 1351)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1351 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1352 (hd : (¬ 5 ∣ 1352)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1352 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1353 (hd : (¬ 5 ∣ 1353)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1353 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1354 (hd : (¬ 5 ∣ 1354)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1354 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1355 (hd : (¬ 5 ∣ 1355)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1355 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1356 (hd : (¬ 5 ∣ 1356)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1356 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1357 (hd : (¬ 5 ∣ 1357)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1357 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1358 (hd : (¬ 5 ∣ 1358)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1358 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1359 (hd : (¬ 5 ∣ 1359)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1359 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1360 (hd : (¬ 5 ∣ 1360)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1360 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1361 (hd : (¬ 5 ∣ 1361)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1361 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1362 (hd : (¬ 5 ∣ 1362)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1362 - q * 25).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_1363 (hd : (¬ 5 ∣ 1363)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1363 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1364 (hd : (¬ 5 ∣ 1364)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1364 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1365 (hd : (¬ 5 ∣ 1365)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1365 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1366 (hd : (¬ 5 ∣ 1366)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1366 - q * 25).Prime :=
  ⟨23, by norm_num, by norm_num⟩
private theorem exists_1367 (hd : (¬ 5 ∣ 1367)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1367 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1368 (hd : (¬ 5 ∣ 1368)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1368 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1369 (hd : (¬ 5 ∣ 1369)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1369 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1370 (hd : (¬ 5 ∣ 1370)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1370 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1371 (hd : (¬ 5 ∣ 1371)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1371 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1372 (hd : (¬ 5 ∣ 1372)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1372 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1373 (hd : (¬ 5 ∣ 1373)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1373 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1374 (hd : (¬ 5 ∣ 1374)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1374 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1375 (hd : (¬ 5 ∣ 1375)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1375 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1376 (hd : (¬ 5 ∣ 1376)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1376 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1377 (hd : (¬ 5 ∣ 1377)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1377 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1378 (hd : (¬ 5 ∣ 1378)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1378 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1379 (hd : (¬ 5 ∣ 1379)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1379 - q * 25).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1380 (hd : (¬ 5 ∣ 1380)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1380 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1381 (hd : (¬ 5 ∣ 1381)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1381 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1382 (hd : (¬ 5 ∣ 1382)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1382 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1383 (hd : (¬ 5 ∣ 1383)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1383 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1384 (hd : (¬ 5 ∣ 1384)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1384 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1385 (hd : (¬ 5 ∣ 1385)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1385 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1386 (hd : (¬ 5 ∣ 1386)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1386 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1387 (hd : (¬ 5 ∣ 1387)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1387 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1388 (hd : (¬ 5 ∣ 1388)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1388 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1389 (hd : (¬ 5 ∣ 1389)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1389 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1390 (hd : (¬ 5 ∣ 1390)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1390 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1391 (hd : (¬ 5 ∣ 1391)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1391 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1392 (hd : (¬ 5 ∣ 1392)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1392 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1393 (hd : (¬ 5 ∣ 1393)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1393 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1394 (hd : (¬ 5 ∣ 1394)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1394 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1395 (hd : (¬ 5 ∣ 1395)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1395 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1396 (hd : (¬ 5 ∣ 1396)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1396 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1397 (hd : (¬ 5 ∣ 1397)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1397 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1398 (hd : (¬ 5 ∣ 1398)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1398 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1399 (hd : (¬ 5 ∣ 1399)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1399 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1400 (hd : (¬ 5 ∣ 1400)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1400 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1401 (hd : (¬ 5 ∣ 1401)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1401 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1402 (hd : (¬ 5 ∣ 1402)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1402 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1403 (hd : (¬ 5 ∣ 1403)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1403 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1404 (hd : (¬ 5 ∣ 1404)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1404 - q * 25).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1405 (hd : (¬ 5 ∣ 1405)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1405 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1406 (hd : (¬ 5 ∣ 1406)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1406 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1407 (hd : (¬ 5 ∣ 1407)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1407 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1408 (hd : (¬ 5 ∣ 1408)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1408 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1409 (hd : (¬ 5 ∣ 1409)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1409 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1410 (hd : (¬ 5 ∣ 1410)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1410 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1411 (hd : (¬ 5 ∣ 1411)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1411 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1412 (hd : (¬ 5 ∣ 1412)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1412 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1413 (hd : (¬ 5 ∣ 1413)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1413 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1414 (hd : (¬ 5 ∣ 1414)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1414 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1415 (hd : (¬ 5 ∣ 1415)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1415 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1416 (hd : (¬ 5 ∣ 1416)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1416 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1417 (hd : (¬ 5 ∣ 1417)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1417 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1418 (hd : (¬ 5 ∣ 1418)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1418 - q * 25).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1419 (hd : (¬ 5 ∣ 1419)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1419 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1420 (hd : (¬ 5 ∣ 1420)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1420 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1421 (hd : (¬ 5 ∣ 1421)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1421 - q * 25).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1422 (hd : (¬ 5 ∣ 1422)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1422 - q * 25).Prime :=
  ⟨31, by norm_num, by norm_num⟩
private theorem exists_1423 (hd : (¬ 5 ∣ 1423)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1423 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1424 (hd : (¬ 5 ∣ 1424)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1424 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1425 (hd : (¬ 5 ∣ 1425)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1425 - q * 25).Prime :=
  absurd hd (by norm_num)
private theorem exists_1426 (hd : (¬ 5 ∣ 1426)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1426 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1427 (hd : (¬ 5 ∣ 1427)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1427 - q * 25).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1428 (hd : (¬ 5 ∣ 1428)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1428 - q * 25).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1429 (hd : (¬ 5 ∣ 1429)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1429 - q * 25).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_1430 (hd : (¬ 5 ∣ 1430)) :
    ∃ q : ℕ, q.Prime ∧ (6 * 1430 - q * 25).Prime :=
  absurd hd (by norm_num)

private theorem block_1281_1305 (m : ℕ) (hlo : 1281 ≤ m) (hhi : m ≤ 1305) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1305 h0
private theorem block_1306_1330 (m : ℕ) (hlo : 1306 ≤ m) (hhi : m ≤ 1330) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1330 h0
private theorem block_1331_1355 (m : ℕ) (hlo : 1331 ≤ m) (hhi : m ≤ 1355) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1355 h0
private theorem block_1356_1380 (m : ℕ) (hlo : 1356 ≤ m) (hhi : m ≤ 1380) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1376 h0
  · exact exists_1377 h0
  · exact exists_1378 h0
  · exact exists_1379 h0
  · exact exists_1380 h0
private theorem block_1381_1405 (m : ℕ) (hlo : 1381 ≤ m) (hhi : m ≤ 1405) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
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
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
private theorem block_1406_1430 (m : ℕ) (hlo : 1406 ≤ m) (hhi : m ≤ 1430) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  interval_cases m
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0

private theorem of_range (m : ℕ) (hlo : 1281 ≤ m) (hN : m ≤ 1430) (h0 : (¬ 5 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime := by
  rcases Nat.lt_or_ge m 1306 with h1306 | h1306
  · exact block_1281_1305 m hlo (Nat.lt_succ_iff.mp h1306) h0
  rcases Nat.lt_or_ge m 1331 with h1331 | h1331
  · exact block_1306_1330 m h1306 (Nat.lt_succ_iff.mp h1331) h0
  rcases Nat.lt_or_ge m 1356 with h1356 | h1356
  · exact block_1331_1355 m h1331 (Nat.lt_succ_iff.mp h1356) h0
  rcases Nat.lt_or_ge m 1381 with h1381 | h1381
  · exact block_1356_1380 m h1356 (Nat.lt_succ_iff.mp h1381) h0
  rcases Nat.lt_or_ge m 1406 with h1406 | h1406
  · exact block_1381_1405 m h1381 (Nat.lt_succ_iff.mp h1406) h0
  exact block_1406_1430 m h1406 hN h0

def H1 : Prop := ∀ m : ℕ, 1280 < m → m ≤ 1430 → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

def H2 : Prop := ∀ m : ℕ, 1430 < m → (¬ 5 ∣ m) → ∃ q : ℕ, q.Prime ∧ (6 * m - q * 25).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1281 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1430
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a343897.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1301 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1301 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 35, 1232, by decide, by decide, by decide, by decide, ⟨219212, by decide⟩⟩
private theorem exists_1302 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1302 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 1205, 91, by decide, by decide, by decide, by decide, ⟨478196, by decide⟩⟩
private theorem exists_1303 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1303 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 159, 1104, by decide, by decide, by decide, by decide, ⟨774432, by decide⟩⟩
private theorem exists_1304 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1304 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨32, 1112, 128, by decide, by decide, by decide, by decide, ⟨636928, by decide⟩⟩
private theorem exists_1305 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1305 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1035, 252, by decide, by decide, by decide, by decide, ⟨1137564, by decide⟩⟩
private theorem exists_1306 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1306 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 1267, 13, by decide, by decide, by decide, by decide, ⟨97448, by decide⟩⟩
private theorem exists_1307 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1307 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 53, 1216, by decide, by decide, by decide, by decide, ⟨307268, by decide⟩⟩
private theorem exists_1308 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1308 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 20, 1232, by decide, by decide, by decide, by decide, ⟨214592, by decide⟩⟩
private theorem exists_1309 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1309 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 1040, 253, by decide, by decide, by decide, by decide, ⟨1147448, by decide⟩⟩
private theorem exists_1310 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1310 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 1262, 32, by decide, by decide, by decide, by decide, ⟨180608, by decide⟩⟩
private theorem exists_1311 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1311 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1265, 24, by decide, by decide, by decide, by decide, ⟨143572, by decide⟩⟩
private theorem exists_1312 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1312 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨48, 560, 656, by decide, by decide, by decide, by decide, ⟨1613824, by decide⟩⟩
private theorem exists_1313 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1313 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 117, 1170, by decide, by decide, by decide, by decide, ⟨602316, by decide⟩⟩
private theorem exists_1314 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1314 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 1196, 114, by decide, by decide, by decide, by decide, ⟨594388, by decide⟩⟩
private theorem exists_1315 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1315 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 17, 1292, by decide, by decide, by decide, by decide, ⟨97988, by decide⟩⟩
private theorem exists_1316 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1316 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨47, 1175, 47, by decide, by decide, by decide, by decide, ⟨326932, by decide⟩⟩
private theorem exists_1317 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1317 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 48, 1221, by decide, by decide, by decide, by decide, ⟨300312, by decide⟩⟩
private theorem exists_1318 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1318 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 134, 1174, by decide, by decide, by decide, by decide, ⟨686458, by decide⟩⟩
private theorem exists_1319 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1319 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 286, 1011, by decide, by decide, by decide, by decide, ⟨1261843, by decide⟩⟩
private theorem exists_1320 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1320 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 1120, 168, by decide, by decide, by decide, by decide, ⟨823424, by decide⟩⟩
private theorem exists_1321 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1321 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 244, 1037, by decide, by decide, by decide, by decide, ⟨1108736, by decide⟩⟩
private theorem exists_1322 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1322 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 104, 1170, by decide, by decide, by decide, by decide, ⟨551616, by decide⟩⟩
private theorem exists_1323 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1323 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 77, 1232, by decide, by decide, by decide, by decide, ⟨416108, by decide⟩⟩
private theorem exists_1324 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1324 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨60, 52, 1152, by decide, by decide, by decide, by decide, ⟨454848, by decide⟩⟩
private theorem exists_1325 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1325 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 1205, 80, by decide, by decide, by decide, by decide, ⟨431200, by decide⟩⟩
private theorem exists_1326 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1326 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 1105, 187, by decide, by decide, by decide, by decide, ⟨903992, by decide⟩⟩
private theorem exists_1327 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1327 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 159, 1152, by decide, by decide, by decide, by decide, ⟨799968, by decide⟩⟩
private theorem exists_1328 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1328 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨44, 44, 1196, by decide, by decide, by decide, by decide, ⟨364672, by decide⟩⟩
private theorem exists_1329 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1329 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 23, 1288, by decide, by decide, by decide, by decide, ⟨143428, by decide⟩⟩
private theorem exists_1330 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1330 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 156, 1144, by decide, by decide, by decide, by decide, ⟨783432, by decide⟩⟩
private theorem exists_1331 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1331 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 91, 1200, by decide, by decide, by decide, by decide, ⟨493280, by decide⟩⟩
private theorem exists_1332 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1332 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1284, 36, by decide, by decide, by decide, by decide, ⟨203832, by decide⟩⟩
private theorem exists_1333 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1333 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨49, 1225, 10, by decide, by decide, by decide, by decide, ⟨245980, by decide⟩⟩
private theorem exists_1334 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1334 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 568, 742, by decide, by decide, by decide, by decide, ⟨1837912, by decide⟩⟩
private theorem exists_1335 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1335 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 105, 1224, by decide, by decide, by decide, by decide, ⟨560556, by decide⟩⟩
private theorem exists_1336 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1336 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 872, 448, by decide, by decide, by decide, by decide, ⟨1703168, by decide⟩⟩
private theorem exists_1337 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1337 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 875, 440, by decide, by decide, by decide, by decide, ⟨1678820, by decide⟩⟩
private theorem exists_1338 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1338 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 468, 792, by decide, by decide, by decide, by decide, ⟨1625832, by decide⟩⟩
private theorem exists_1339 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1339 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨36, 643, 624, by decide, by decide, by decide, by decide, ⟨1755552, by decide⟩⟩
private theorem exists_1340 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1340 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 910, 416, by decide, by decide, by decide, by decide, ⟨1650376, by decide⟩⟩
private theorem exists_1341 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1341 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 973, 358, by decide, by decide, by decide, by decide, ⟨1518508, by decide⟩⟩
private theorem exists_1342 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1342 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 88, 1232, by decide, by decide, by decide, by decide, ⟨478192, by decide⟩⟩
private theorem exists_1343 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1343 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 14, 1323, by decide, by decide, by decide, by decide, ⟨83517, by decide⟩⟩
private theorem exists_1344 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1344 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 936, 360, by decide, by decide, by decide, by decide, ⟨1472256, by decide⟩⟩
private theorem exists_1345 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1345 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 1275, 36, by decide, by decide, by decide, by decide, ⟨218076, by decide⟩⟩
private theorem exists_1346 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1346 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨26, 650, 644, by decide, by decide, by decide, by decide, ⟨1828112, by decide⟩⟩
private theorem exists_1347 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1347 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨21, 1218, 87, by decide, by decide, by decide, by decide, ⟨473193, by decide⟩⟩
private theorem exists_1348 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1348 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 476, 816, by decide, by decide, by decide, by decide, ⟨1698368, by decide⟩⟩
private theorem exists_1349 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1349 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 247, 1064, by decide, by decide, by decide, by decide, ⟨1150868, by decide⟩⟩
private theorem exists_1350 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1350 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 1340, 2, by decide, by decide, by decide, by decide, ⟨24416, by decide⟩⟩
private theorem exists_1351 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1351 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1285, 44, by decide, by decide, by decide, by decide, ⟨252868, by decide⟩⟩
private theorem exists_1352 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1352 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 104, 1216, by decide, by decide, by decide, by decide, ⟨561152, by decide⟩⟩
private theorem exists_1353 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1353 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 420, 921, by decide, by decide, by decide, by decide, ⟨1686402, by decide⟩⟩
private theorem exists_1354 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1354 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨50, 236, 1018, by decide, by decide, by decide, by decide, ⟨1083524, by decide⟩⟩
private theorem exists_1355 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1355 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 557, 760, by decide, by decide, by decide, by decide, ⟨1847332, by decide⟩⟩
private theorem exists_1356 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1356 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 168, 1140, by decide, by decide, by decide, by decide, ⟨847872, by decide⟩⟩
private theorem exists_1357 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1357 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 755, 588, by decide, by decide, by decide, by decide, ⟨1935332, by decide⟩⟩
private theorem exists_1358 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1358 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 28, 1302, by decide, by decide, by decide, by decide, ⟨186788, by decide⟩⟩
private theorem exists_1359 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1359 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 26, 1299, by decide, by decide, by decide, by decide, ⟨189257, by decide⟩⟩
private theorem exists_1360 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1360 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 1336, 8, by decide, by decide, by decide, by decide, ⟨63232, by decide⟩⟩
private theorem exists_1361 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1361 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 715, 624, by decide, by decide, by decide, by decide, ⟨1945372, by decide⟩⟩
private theorem exists_1362 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1362 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 1328, 32, by decide, by decide, by decide, by decide, ⟨185312, by decide⟩⟩
private theorem exists_1363 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1363 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 466, 879, by decide, by decide, by decide, by decide, ⟨1786053, by decide⟩⟩
private theorem exists_1364 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1364 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 406, 928, by decide, by decide, by decide, by decide, ⟨1644184, by decide⟩⟩
private theorem exists_1365 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1365 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 721, 630, by decide, by decide, by decide, by decide, ⟨1980188, by decide⟩⟩
private theorem exists_1366 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1366 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 788, 518, by decide, by decide, by decide, by decide, ⟨1783708, by decide⟩⟩
private theorem exists_1367 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1367 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 637, 720, by decide, by decide, by decide, by decide, ⟨1999300, by decide⟩⟩
private theorem exists_1368 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1368 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨4, 1352, 8, by decide, by decide, by decide, by decide, ⟨51872, by decide⟩⟩
private theorem exists_1369 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1369 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 1057, 294, by decide, by decide, by decide, by decide, ⟨1355172, by decide⟩⟩
private theorem exists_1370 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1370 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨1, 350, 1018, by decide, by decide, by decide, by decide, ⟨1553086, by decide⟩⟩
private theorem exists_1371 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1371 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨33, 957, 348, by decide, by decide, by decide, by decide, ⟨1458468, by decide⟩⟩
private theorem exists_1372 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1372 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨49, 1225, 49, by decide, by decide, by decide, by decide, ⟨355348, by decide⟩⟩
private theorem exists_1373 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1373 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 1300, 53, by decide, by decide, by decide, by decide, ⟨304810, by decide⟩⟩
private theorem exists_1374 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1374 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 994, 374, by decide, by decide, by decide, by decide, ⟨1620502, by decide⟩⟩
private theorem exists_1375 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1375 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1113, 252, by decide, by decide, by decide, by decide, ⟨1222788, by decide⟩⟩
private theorem exists_1376 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1376 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨28, 1092, 228, by decide, by decide, by decide, by decide, ⟨1092672, by decide⟩⟩
private theorem exists_1377 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1377 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 13, 1352, by decide, by decide, by decide, by decide, ⟨88192, by decide⟩⟩
private theorem exists_1378 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1378 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 974, 336, by decide, by decide, by decide, by decide, ⟨1433968, by decide⟩⟩
private theorem exists_1379 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1379 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 1325, 4, by decide, by decide, by decide, by decide, ⟨134500, by decide⟩⟩
private theorem exists_1380 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1380 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨43, 821, 473, by decide, by decide, by decide, by decide, ⟨1702112, by decide⟩⟩
private theorem exists_1381 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1381 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 344, 989, by decide, by decide, by decide, by decide, ⟨1488832, by decide⟩⟩
private theorem exists_1382 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1382 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 30, 1316, by decide, by decide, by decide, by decide, ⟨214224, by decide⟩⟩
private theorem exists_1383 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1383 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 273, 1092, by decide, by decide, by decide, by decide, ⟨1300572, by decide⟩⟩
private theorem exists_1384 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1384 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 546, 810, by decide, by decide, by decide, by decide, ⟨1928976, by decide⟩⟩
private theorem exists_1385 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1385 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨7, 175, 1196, by decide, by decide, by decide, by decide, ⟨913444, by decide⟩⟩
private theorem exists_1386 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1386 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 354, 1026, by decide, by decide, by decide, by decide, ⟨1583262, by decide⟩⟩
private theorem exists_1387 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1387 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨39, 1183, 126, by decide, by decide, by decide, by decide, ⟨675948, by decide⟩⟩
private theorem exists_1388 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1388 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨19, 742, 608, by decide, by decide, by decide, by decide, ⟨1968248, by decide⟩⟩
private theorem exists_1389 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1389 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 1379, 4, by decide, by decide, by decide, by decide, ⟨29188, by decide⟩⟩
private theorem exists_1390 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1390 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 46, 1334, by decide, by decide, by decide, by decide, ⟨269882, by decide⟩⟩
private theorem exists_1391 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1391 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 1339, 26, by decide, by decide, by decide, by decide, ⟨166972, by decide⟩⟩
private theorem exists_1392 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1392 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 16, 1360, by decide, by decide, by decide, by decide, ⟨111488, by decide⟩⟩
private theorem exists_1393 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1393 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 250, 1109, by decide, by decide, by decide, by decide, ⟨1212881, by decide⟩⟩
private theorem exists_1394 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1394 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 596, 792, by decide, by decide, by decide, by decide, ⟨2057592, by decide⟩⟩
private theorem exists_1395 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1395 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 22, 1353, by decide, by decide, by decide, by decide, ⟨148808, by decide⟩⟩
private theorem exists_1396 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1396 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨30, 8, 1328, by decide, by decide, by decide, by decide, ⟨219488, by decide⟩⟩
private theorem exists_1397 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1397 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨51, 259, 1036, by decide, by decide, by decide, by decide, ⟨1204868, by decide⟩⟩
private theorem exists_1398 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1398 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 882, 462, by decide, by decide, by decide, by decide, ⟨1780002, by decide⟩⟩
private theorem exists_1399 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1399 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨23, 529, 824, by decide, by decide, by decide, by decide, ⟨1903388, by decide⟩⟩
private theorem exists_1400 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1400 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 80, 1280, by decide, by decide, by decide, by decide, ⟨467200, by decide⟩⟩
private theorem exists_1401 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1401 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨53, 106, 1189, by decide, by decide, by decide, by decide, ⟨646123, by decide⟩⟩
private theorem exists_1402 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1402 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1334, 58, by decide, by decide, by decide, by decide, ⟨338314, by decide⟩⟩
private theorem exists_1403 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1403 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 260, 1107, by decide, by decide, by decide, by decide, ⟨1259298, by decide⟩⟩
private theorem exists_1404 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1404 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 184, 1200, by decide, by decide, by decide, by decide, ⟨964640, by decide⟩⟩
private theorem exists_1405 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1405 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1085, 310, by decide, by decide, by decide, by decide, ⟨1466300, by decide⟩⟩
private theorem exists_1406 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1406 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨2, 1390, 12, by decide, by decide, by decide, by decide, ⟨73552, by decide⟩⟩
private theorem exists_1407 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1407 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨24, 1008, 351, by decide, by decide, by decide, by decide, ⟨1545912, by decide⟩⟩
private theorem exists_1408 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1408 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨14, 1058, 322, by decide, by decide, by decide, by decide, ⟨1486352, by decide⟩⟩
private theorem exists_1409 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1409 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨22, 397, 968, by decide, by decide, by decide, by decide, ⟨1679392, by decide⟩⟩
private theorem exists_1410 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1410 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 520, 880, by decide, by decide, by decide, by decide, ⟨1994800, by decide⟩⟩
private theorem exists_1411 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1411 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 77, 1312, by decide, by decide, by decide, by decide, ⟨447172, by decide⟩⟩
private theorem exists_1412 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1412 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨47, 49, 1269, by decide, by decide, by decide, by decide, ⟨420368, by decide⟩⟩
private theorem exists_1413 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1413 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨51, 1173, 138, by decide, by decide, by decide, by decide, ⟨746028, by decide⟩⟩
private theorem exists_1414 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1414 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 322, 1080, by decide, by decide, by decide, by decide, ⟨1516272, by decide⟩⟩
private theorem exists_1415 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1415 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 885, 480, by decide, by decide, by decide, by decide, ⟨1854900, by decide⟩⟩
private theorem exists_1416 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1416 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 624, 768, by decide, by decide, by decide, by decide, ⟨2089728, by decide⟩⟩
private theorem exists_1417 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1417 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 223, 1144, by decide, by decide, by decide, by decide, ⟨1122844, by decide⟩⟩
private theorem exists_1418 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1418 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 686, 720, by decide, by decide, by decide, by decide, ⟨2153136, by decide⟩⟩
private theorem exists_1419 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1419 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 277, 1108, by decide, by decide, by decide, by decide, ⟨1341788, by decide⟩⟩
private theorem exists_1420 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1420 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 260, 1120, by decide, by decide, by decide, by decide, ⟨1275200, by decide⟩⟩
private theorem exists_1421 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1421 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨17, 146, 1241, by decide, by decide, by decide, by decide, ⟨797963, by decide⟩⟩
private theorem exists_1422 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1422 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨3, 8, 1408, by decide, by decide, by decide, by decide, ⟨54112, by decide⟩⟩
private theorem exists_1423 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1423 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 10, 1359, by decide, by decide, by decide, by decide, ⟨206289, by decide⟩⟩
private theorem exists_1424 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1424 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨16, 48, 1344, by decide, by decide, by decide, by decide, ⟨304128, by decide⟩⟩
private theorem exists_1425 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1425 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 90, 1323, by decide, by decide, by decide, by decide, ⟨520776, by decide⟩⟩
private theorem exists_1426 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1426 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 2, 1408, by decide, by decide, by decide, by decide, ⟨61888, by decide⟩⟩
private theorem exists_1427 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1427 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨96, 416, 819, by decide, by decide, by decide, by decide, ⟨1552512, by decide⟩⟩
private theorem exists_1428 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1428 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨18, 140, 1252, by decide, by decide, by decide, by decide, ⟨773672, by decide⟩⟩
private theorem exists_1429 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1429 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨20, 268, 1121, by decide, by decide, by decide, by decide, ⟨1315264, by decide⟩⟩
private theorem exists_1430 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1430 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 710, 710, by decide, by decide, by decide, by decide, ⟨2197450, by decide⟩⟩
private theorem exists_1431 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1431 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 660, 759, by decide, by decide, by decide, by decide, ⟨2183742, by decide⟩⟩
private theorem exists_1432 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1432 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨13, 1339, 67, by decide, by decide, by decide, by decide, ⟨397228, by decide⟩⟩
private theorem exists_1433 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1433 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨99, 69, 1166, by decide, by decide, by decide, by decide, ⟨714252, by decide⟩⟩
private theorem exists_1434 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1434 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨15, 142, 1262, by decide, by decide, by decide, by decide, ⟨787802, by decide⟩⟩
private theorem exists_1435 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1435 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 265, 1160, by decide, by decide, by decide, by decide, ⟨1340300, by decide⟩⟩
private theorem exists_1436 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1436 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨8, 236, 1184, by decide, by decide, by decide, by decide, ⟨1219072, by decide⟩⟩
private theorem exists_1437 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1437 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨27, 18, 1365, by decide, by decide, by decide, by decide, ⟨225531, by decide⟩⟩
private theorem exists_1438 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1438 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 12, 1416, by decide, by decide, by decide, by decide, ⟨83304, by decide⟩⟩
private theorem exists_1439 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1439 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨9, 145, 1276, by decide, by decide, by decide, by decide, ⟨808868, by decide⟩⟩
private theorem exists_1440 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1440 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨6, 1338, 90, by decide, by decide, by decide, by decide, ⟨525888, by decide⟩⟩
private theorem exists_1441 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1441 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨77, 539, 748, by decide, by decide, by decide, by decide, ⟨1792252, by decide⟩⟩
private theorem exists_1442 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1442 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 358, 1016, by decide, by decide, by decide, by decide, ⟨1597072, by decide⟩⟩
private theorem exists_1443 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1443 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨34, 1298, 77, by decide, by decide, by decide, by decide, ⟨470272, by decide⟩⟩
private theorem exists_1444 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1444 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨12, 920, 500, by decide, by decide, by decide, by decide, ⟨2005840, by decide⟩⟩
private theorem exists_1445 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1445 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨25, 295, 1100, by decide, by decide, by decide, by decide, ⟨1422500, by decide⟩⟩
private theorem exists_1446 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1446 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨5, 1018, 418, by decide, by decide, by decide, by decide, ⟨1854962, by decide⟩⟩
private theorem exists_1447 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1447 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨57, 991, 342, by decide, by decide, by decide, by decide, ⟨1498188, by decide⟩⟩
private theorem exists_1448 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1448 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨31, 682, 704, by decide, by decide, by decide, by decide, ⟨2097832, by decide⟩⟩
private theorem exists_1449 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1449 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨11, 1262, 165, by decide, by decide, by decide, by decide, ⟨909403, by decide⟩⟩
private theorem exists_1450 :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 1450 = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) :=
  ⟨10, 182, 1248, by decide, by decide, by decide, by decide, ⟨992368, by decide⟩⟩

private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  interval_cases n
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450

private theorem of_range (n : ℕ) (hlo : 1301 ≤ n) (hN : n ≤ 1450) :
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2) := by
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n hlo (Nat.lt_succ_iff.mp h1326)
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351)
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376)
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426)
  exact block_1426_1450 n h1426 hN

def H1 : Prop := ∀ n : ℕ, 1300 < n → n ≤ 1450 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

def H2 : Prop := ∀ n : ℕ, 1450 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = 2 * x + y + z ∧ IsSquare (16 * x ^ 2 * y ^ 2 + 19 * y ^ 2 * z ^ 2 + 29 * z ^ 2 * x ^ 2)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1301 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1450
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a343897_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

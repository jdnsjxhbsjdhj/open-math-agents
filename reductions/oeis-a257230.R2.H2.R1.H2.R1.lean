import OMAReductions.R_oeis_a257230_R2_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1 at k = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1

private theorem exists_1151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1151*(1151+1) ∧ 1151*(1151+1) < q ∧ q-p < 1151 :=
  ⟨1324819, 1325959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1152*(1152+1) ∧ 1152*(1152+1) < q ∧ q-p < 1152 :=
  ⟨1327133, 1328269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1153*(1153+1) ∧ 1153*(1153+1) < q ∧ q-p < 1153 :=
  ⟨1329437, 1330577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1154*(1154+1) ∧ 1154*(1154+1) < q ∧ q-p < 1154 :=
  ⟨1331749, 1332893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1155*(1155+1) ∧ 1155*(1155+1) < q ∧ q-p < 1155 :=
  ⟨1334057, 1335199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1156*(1156+1) ∧ 1156*(1156+1) < q ∧ q-p < 1156 :=
  ⟨1336393, 1337507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1157*(1157+1) ∧ 1157*(1157+1) < q ∧ q-p < 1157 :=
  ⟨1338661, 1339813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1158*(1158+1) ∧ 1158*(1158+1) < q ∧ q-p < 1158 :=
  ⟨1341007, 1342139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1159*(1159+1) ∧ 1159*(1159+1) < q ∧ q-p < 1159 :=
  ⟨1343299, 1344457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1160*(1160+1) ∧ 1160*(1160+1) < q ∧ q-p < 1160 :=
  ⟨1345621, 1346773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1161*(1161+1) ∧ 1161*(1161+1) < q ∧ q-p < 1161 :=
  ⟨1347937, 1349087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1162*(1162+1) ∧ 1162*(1162+1) < q ∧ q-p < 1162 :=
  ⟨1350257, 1351417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1163*(1163+1) ∧ 1163*(1163+1) < q ∧ q-p < 1163 :=
  ⟨1352597, 1353733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1164*(1164+1) ∧ 1164*(1164+1) < q ∧ q-p < 1164 :=
  ⟨1354931, 1356067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1165*(1165+1) ∧ 1165*(1165+1) < q ∧ q-p < 1165 :=
  ⟨1357333, 1358393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1166*(1166+1) ∧ 1166*(1166+1) < q ∧ q-p < 1166 :=
  ⟨1359571, 1360729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1167*(1167+1) ∧ 1167*(1167+1) < q ∧ q-p < 1167 :=
  ⟨1361903, 1363069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1168*(1168+1) ∧ 1168*(1168+1) < q ∧ q-p < 1168 :=
  ⟨1364287, 1365431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1169*(1169+1) ∧ 1169*(1169+1) < q ∧ q-p < 1169 :=
  ⟨1366597, 1367749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1170*(1170+1) ∧ 1170*(1170+1) < q ∧ q-p < 1170 :=
  ⟨1368911, 1370077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1171*(1171+1) ∧ 1171*(1171+1) < q ∧ q-p < 1171 :=
  ⟨1371259, 1372417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1172*(1172+1) ∧ 1172*(1172+1) < q ∧ q-p < 1172 :=
  ⟨1373591, 1374761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1173*(1173+1) ∧ 1173*(1173+1) < q ∧ q-p < 1173 :=
  ⟨1375937, 1377107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1174*(1174+1) ∧ 1174*(1174+1) < q ∧ q-p < 1174 :=
  ⟨1378301, 1379461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1175*(1175+1) ∧ 1175*(1175+1) < q ∧ q-p < 1175 :=
  ⟨1380653, 1381819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1176*(1176+1) ∧ 1176*(1176+1) < q ∧ q-p < 1176 :=
  ⟨1382999, 1384171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1177*(1177+1) ∧ 1177*(1177+1) < q ∧ q-p < 1177 :=
  ⟨1385383, 1386551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1178*(1178+1) ∧ 1178*(1178+1) < q ∧ q-p < 1178 :=
  ⟨1387717, 1388873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1179*(1179+1) ∧ 1179*(1179+1) < q ∧ q-p < 1179 :=
  ⟨1390069, 1391233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1180*(1180+1) ∧ 1180*(1180+1) < q ∧ q-p < 1180 :=
  ⟨1392431, 1393589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1181*(1181+1) ∧ 1181*(1181+1) < q ∧ q-p < 1181 :=
  ⟨1394777, 1395943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1182*(1182+1) ∧ 1182*(1182+1) < q ∧ q-p < 1182 :=
  ⟨1397131, 1398307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1183*(1183+1) ∧ 1183*(1183+1) < q ∧ q-p < 1183 :=
  ⟨1399507, 1400687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1184*(1184+1) ∧ 1184*(1184+1) < q ∧ q-p < 1184 :=
  ⟨1401937, 1403057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1185*(1185+1) ∧ 1185*(1185+1) < q ∧ q-p < 1185 :=
  ⟨1404257, 1405421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1186*(1186+1) ∧ 1186*(1186+1) < q ∧ q-p < 1186 :=
  ⟨1406609, 1407793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1187*(1187+1) ∧ 1187*(1187+1) < q ∧ q-p < 1187 :=
  ⟨1408987, 1410163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1188*(1188+1) ∧ 1188*(1188+1) < q ∧ q-p < 1188 :=
  ⟨1411369, 1412539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1189*(1189+1) ∧ 1189*(1189+1) < q ∧ q-p < 1189 :=
  ⟨1413749, 1414913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1190*(1190+1) ∧ 1190*(1190+1) < q ∧ q-p < 1190 :=
  ⟨1416113, 1417301, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1191*(1191+1) ∧ 1191*(1191+1) < q ∧ q-p < 1191 :=
  ⟨1418491, 1419673, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1192*(1192+1) ∧ 1192*(1192+1) < q ∧ q-p < 1192 :=
  ⟨1420879, 1422061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1193*(1193+1) ∧ 1193*(1193+1) < q ∧ q-p < 1193 :=
  ⟨1423259, 1424443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1194*(1194+1) ∧ 1194*(1194+1) < q ∧ q-p < 1194 :=
  ⟨1425661, 1426847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1195*(1195+1) ∧ 1195*(1195+1) < q ∧ q-p < 1195 :=
  ⟨1428041, 1429231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1196*(1196+1) ∧ 1196*(1196+1) < q ∧ q-p < 1196 :=
  ⟨1430419, 1431613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1197*(1197+1) ∧ 1197*(1197+1) < q ∧ q-p < 1197 :=
  ⟨1432841, 1434011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1198*(1198+1) ∧ 1198*(1198+1) < q ∧ q-p < 1198 :=
  ⟨1435219, 1436411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1199*(1199+1) ∧ 1199*(1199+1) < q ∧ q-p < 1199 :=
  ⟨1437629, 1438817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1200*(1200+1) ∧ 1200*(1200+1) < q ∧ q-p < 1200 :=
  ⟨1440011, 1441201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1201*(1201+1) ∧ 1201*(1201+1) < q ∧ q-p < 1201 :=
  ⟨1442429, 1443613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1202*(1202+1) ∧ 1202*(1202+1) < q ∧ q-p < 1202 :=
  ⟨1444811, 1446007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1203*(1203+1) ∧ 1203*(1203+1) < q ∧ q-p < 1203 :=
  ⟨1447223, 1448423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1204*(1204+1) ∧ 1204*(1204+1) < q ∧ q-p < 1204 :=
  ⟨1449647, 1450847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1205*(1205+1) ∧ 1205*(1205+1) < q ∧ q-p < 1205 :=
  ⟨1452047, 1453241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1206*(1206+1) ∧ 1206*(1206+1) < q ∧ q-p < 1206 :=
  ⟨1454459, 1455653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1207*(1207+1) ∧ 1207*(1207+1) < q ∧ q-p < 1207 :=
  ⟨1456867, 1458071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1208*(1208+1) ∧ 1208*(1208+1) < q ∧ q-p < 1208 :=
  ⟨1459277, 1460479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1209*(1209+1) ∧ 1209*(1209+1) < q ∧ q-p < 1209 :=
  ⟨1461683, 1462891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1210*(1210+1) ∧ 1210*(1210+1) < q ∧ q-p < 1210 :=
  ⟨1464131, 1465313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1211*(1211+1) ∧ 1211*(1211+1) < q ∧ q-p < 1211 :=
  ⟨1466551, 1467749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1212*(1212+1) ∧ 1212*(1212+1) < q ∧ q-p < 1212 :=
  ⟨1468963, 1470173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1213*(1213+1) ∧ 1213*(1213+1) < q ∧ q-p < 1213 :=
  ⟨1471397, 1472587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1214*(1214+1) ∧ 1214*(1214+1) < q ∧ q-p < 1214 :=
  ⟨1473841, 1475017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1215*(1215+1) ∧ 1215*(1215+1) < q ∧ q-p < 1215 :=
  ⟨1476253, 1477457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1216*(1216+1) ∧ 1216*(1216+1) < q ∧ q-p < 1216 :=
  ⟨1478683, 1479883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1217*(1217+1) ∧ 1217*(1217+1) < q ∧ q-p < 1217 :=
  ⟨1481099, 1482307, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1218*(1218+1) ∧ 1218*(1218+1) < q ∧ q-p < 1218 :=
  ⟨1483597, 1484803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1219*(1219+1) ∧ 1219*(1219+1) < q ∧ q-p < 1219 :=
  ⟨1486003, 1487191, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1220*(1220+1) ∧ 1220*(1220+1) < q ∧ q-p < 1220 :=
  ⟨1488413, 1489627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1221*(1221+1) ∧ 1221*(1221+1) < q ∧ q-p < 1221 :=
  ⟨1490843, 1492063, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1222*(1222+1) ∧ 1222*(1222+1) < q ∧ q-p < 1222 :=
  ⟨1493291, 1494509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1223*(1223+1) ∧ 1223*(1223+1) < q ∧ q-p < 1223 :=
  ⟨1495771, 1496987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1224*(1224+1) ∧ 1224*(1224+1) < q ∧ q-p < 1224 :=
  ⟨1498213, 1499413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1225*(1225+1) ∧ 1225*(1225+1) < q ∧ q-p < 1225 :=
  ⟨1500643, 1501859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1226*(1226+1) ∧ 1226*(1226+1) < q ∧ q-p < 1226 :=
  ⟨1503113, 1504319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1227*(1227+1) ∧ 1227*(1227+1) < q ∧ q-p < 1227 :=
  ⟨1505563, 1506779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1228*(1228+1) ∧ 1228*(1228+1) < q ∧ q-p < 1228 :=
  ⟨1508033, 1509229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1229*(1229+1) ∧ 1229*(1229+1) < q ∧ q-p < 1229 :=
  ⟨1510469, 1511687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1230*(1230+1) ∧ 1230*(1230+1) < q ∧ q-p < 1230 :=
  ⟨1512923, 1514131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1231*(1231+1) ∧ 1231*(1231+1) < q ∧ q-p < 1231 :=
  ⟨1515377, 1516607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1232*(1232+1) ∧ 1232*(1232+1) < q ∧ q-p < 1232 :=
  ⟨1517869, 1519097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1233*(1233+1) ∧ 1233*(1233+1) < q ∧ q-p < 1233 :=
  ⟨1520329, 1521547, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1234*(1234+1) ∧ 1234*(1234+1) < q ∧ q-p < 1234 :=
  ⟨1522789, 1524007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1235*(1235+1) ∧ 1235*(1235+1) < q ∧ q-p < 1235 :=
  ⟨1525243, 1526467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1236*(1236+1) ∧ 1236*(1236+1) < q ∧ q-p < 1236 :=
  ⟨1527703, 1528937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1237*(1237+1) ∧ 1237*(1237+1) < q ∧ q-p < 1237 :=
  ⟨1530227, 1531447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1238*(1238+1) ∧ 1238*(1238+1) < q ∧ q-p < 1238 :=
  ⟨1532681, 1533899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1239*(1239+1) ∧ 1239*(1239+1) < q ∧ q-p < 1239 :=
  ⟨1535137, 1536373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1240*(1240+1) ∧ 1240*(1240+1) < q ∧ q-p < 1240 :=
  ⟨1537621, 1538851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1241*(1241+1) ∧ 1241*(1241+1) < q ∧ q-p < 1241 :=
  ⟨1540109, 1541333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1242*(1242+1) ∧ 1242*(1242+1) < q ∧ q-p < 1242 :=
  ⟨1542571, 1543811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1243*(1243+1) ∧ 1243*(1243+1) < q ∧ q-p < 1243 :=
  ⟨1545059, 1546297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1244*(1244+1) ∧ 1244*(1244+1) < q ∧ q-p < 1244 :=
  ⟨1547563, 1548787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1245*(1245+1) ∧ 1245*(1245+1) < q ∧ q-p < 1245 :=
  ⟨1550051, 1551289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1246*(1246+1) ∧ 1246*(1246+1) < q ∧ q-p < 1246 :=
  ⟨1552531, 1553771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1247*(1247+1) ∧ 1247*(1247+1) < q ∧ q-p < 1247 :=
  ⟨1555027, 1556263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1248*(1248+1) ∧ 1248*(1248+1) < q ∧ q-p < 1248 :=
  ⟨1557547, 1558757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1249*(1249+1) ∧ 1249*(1249+1) < q ∧ q-p < 1249 :=
  ⟨1560023, 1561267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1250*(1250+1) ∧ 1250*(1250+1) < q ∧ q-p < 1250 :=
  ⟨1562527, 1563773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1251*(1251+1) ∧ 1251*(1251+1) < q ∧ q-p < 1251 :=
  ⟨1565017, 1566263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1252*(1252+1) ∧ 1252*(1252+1) < q ∧ q-p < 1252 :=
  ⟨1567541, 1568767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1253*(1253+1) ∧ 1253*(1253+1) < q ∧ q-p < 1253 :=
  ⟨1570043, 1571267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1254*(1254+1) ∧ 1254*(1254+1) < q ∧ q-p < 1254 :=
  ⟨1572521, 1573771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1255*(1255+1) ∧ 1255*(1255+1) < q ∧ q-p < 1255 :=
  ⟨1575029, 1576283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1256*(1256+1) ∧ 1256*(1256+1) < q ∧ q-p < 1256 :=
  ⟨1577539, 1578793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1257*(1257+1) ∧ 1257*(1257+1) < q ∧ q-p < 1257 :=
  ⟨1580057, 1581311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1258*(1258+1) ∧ 1258*(1258+1) < q ∧ q-p < 1258 :=
  ⟨1582577, 1583833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1259*(1259+1) ∧ 1259*(1259+1) < q ∧ q-p < 1259 :=
  ⟨1585127, 1586371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1260*(1260+1) ∧ 1260*(1260+1) < q ∧ q-p < 1260 :=
  ⟨1587611, 1588861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1261*(1261+1) ∧ 1261*(1261+1) < q ∧ q-p < 1261 :=
  ⟨1590131, 1591391, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1262*(1262+1) ∧ 1262*(1262+1) < q ∧ q-p < 1262 :=
  ⟨1592671, 1593931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1263*(1263+1) ∧ 1263*(1263+1) < q ∧ q-p < 1263 :=
  ⟨1595173, 1596433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1264*(1264+1) ∧ 1264*(1264+1) < q ∧ q-p < 1264 :=
  ⟨1597703, 1598963, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1265*(1265+1) ∧ 1265*(1265+1) < q ∧ q-p < 1265 :=
  ⟨1600241, 1601503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1266*(1266+1) ∧ 1266*(1266+1) < q ∧ q-p < 1266 :=
  ⟨1602817, 1604051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1267*(1267+1) ∧ 1267*(1267+1) < q ∧ q-p < 1267 :=
  ⟨1605299, 1606559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1268*(1268+1) ∧ 1268*(1268+1) < q ∧ q-p < 1268 :=
  ⟨1607833, 1609099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1269*(1269+1) ∧ 1269*(1269+1) < q ∧ q-p < 1269 :=
  ⟨1610417, 1611667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1270*(1270+1) ∧ 1270*(1270+1) < q ∧ q-p < 1270 :=
  ⟨1612927, 1614187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1271*(1271+1) ∧ 1271*(1271+1) < q ∧ q-p < 1271 :=
  ⟨1615477, 1616723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1272*(1272+1) ∧ 1272*(1272+1) < q ∧ q-p < 1272 :=
  ⟨1617989, 1619257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1273*(1273+1) ∧ 1273*(1273+1) < q ∧ q-p < 1273 :=
  ⟨1620547, 1621819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1274*(1274+1) ∧ 1274*(1274+1) < q ∧ q-p < 1274 :=
  ⟨1623091, 1624351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1275*(1275+1) ∧ 1275*(1275+1) < q ∧ q-p < 1275 :=
  ⟨1625629, 1626901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1276*(1276+1) ∧ 1276*(1276+1) < q ∧ q-p < 1276 :=
  ⟨1628183, 1629457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1277*(1277+1) ∧ 1277*(1277+1) < q ∧ q-p < 1277 :=
  ⟨1630763, 1632013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1278*(1278+1) ∧ 1278*(1278+1) < q ∧ q-p < 1278 :=
  ⟨1633319, 1634569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1279*(1279+1) ∧ 1279*(1279+1) < q ∧ q-p < 1279 :=
  ⟨1635889, 1637147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1280*(1280+1) ∧ 1280*(1280+1) < q ∧ q-p < 1280 :=
  ⟨1638431, 1639699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1281*(1281+1) ∧ 1281*(1281+1) < q ∧ q-p < 1281 :=
  ⟨1640971, 1642243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1282*(1282+1) ∧ 1282*(1282+1) < q ∧ q-p < 1282 :=
  ⟨1643539, 1644817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1283*(1283+1) ∧ 1283*(1283+1) < q ∧ q-p < 1283 :=
  ⟨1646101, 1647377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1284*(1284+1) ∧ 1284*(1284+1) < q ∧ q-p < 1284 :=
  ⟨1648697, 1649959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1285*(1285+1) ∧ 1285*(1285+1) < q ∧ q-p < 1285 :=
  ⟨1651229, 1652513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1286*(1286+1) ∧ 1286*(1286+1) < q ∧ q-p < 1286 :=
  ⟨1653853, 1655089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1287*(1287+1) ∧ 1287*(1287+1) < q ∧ q-p < 1287 :=
  ⟨1656383, 1657661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1288*(1288+1) ∧ 1288*(1288+1) < q ∧ q-p < 1288 :=
  ⟨1658963, 1660247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1289*(1289+1) ∧ 1289*(1289+1) < q ∧ q-p < 1289 :=
  ⟨1661549, 1662833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1290*(1290+1) ∧ 1290*(1290+1) < q ∧ q-p < 1290 :=
  ⟨1664227, 1665421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1291*(1291+1) ∧ 1291*(1291+1) < q ∧ q-p < 1291 :=
  ⟨1666711, 1668001, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1292*(1292+1) ∧ 1292*(1292+1) < q ∧ q-p < 1292 :=
  ⟨1669279, 1670561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1293*(1293+1) ∧ 1293*(1293+1) < q ∧ q-p < 1293 :=
  ⟨1671907, 1673167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1294*(1294+1) ∧ 1294*(1294+1) < q ∧ q-p < 1294 :=
  ⟨1674457, 1675733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1295*(1295+1) ∧ 1295*(1295+1) < q ∧ q-p < 1295 :=
  ⟨1677031, 1678321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1296*(1296+1) ∧ 1296*(1296+1) < q ∧ q-p < 1296 :=
  ⟨1679627, 1680919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1297*(1297+1) ∧ 1297*(1297+1) < q ∧ q-p < 1297 :=
  ⟨1682237, 1683523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1298*(1298+1) ∧ 1298*(1298+1) < q ∧ q-p < 1298 :=
  ⟨1684829, 1686109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1299*(1299+1) ∧ 1299*(1299+1) < q ∧ q-p < 1299 :=
  ⟨1687451, 1688741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1300*(1300+1) ∧ 1300*(1300+1) < q ∧ q-p < 1300 :=
  ⟨1690009, 1691303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1151_1175 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1175) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (k : ℕ) (hlo : 1176 ≤ k) (hhi : k ≤ 1200) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
private theorem block_1201_1225 (k : ℕ) (hlo : 1201 ≤ k) (hhi : k ≤ 1225) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
private theorem block_1226_1250 (k : ℕ) (hlo : 1226 ≤ k) (hhi : k ≤ 1250) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
private theorem block_1251_1275 (k : ℕ) (hlo : 1251 ≤ k) (hhi : k ≤ 1275) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
private theorem block_1276_1300 (k : ℕ) (hlo : 1276 ≤ k) (hhi : k ≤ 1300) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem of_range (k : ℕ) (hlo : 1151 ≤ k) (hN : k ≤ 1300) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1176 with h1176 | h1176
  · exact block_1151_1175 k hlo (Nat.lt_succ_iff.mp h1176)
  rcases Nat.lt_or_ge k 1201 with h1201 | h1201
  · exact block_1176_1200 k h1176 (Nat.lt_succ_iff.mp h1201)
  rcases Nat.lt_or_ge k 1226 with h1226 | h1226
  · exact block_1201_1225 k h1201 (Nat.lt_succ_iff.mp h1226)
  rcases Nat.lt_or_ge k 1251 with h1251 | h1251
  · exact block_1226_1250 k h1226 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge k 1276 with h1276 | h1276
  · exact block_1251_1275 k h1251 (Nat.lt_succ_iff.mp h1276)
  exact block_1276_1300 k h1276 hN

def H1 : Prop := ∀ k : ℕ, 1150 < k → k ≤ 1300 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1300 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1151 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1

import OMAReductions.R_oeis_a257230_R2_H1_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1 at k = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1

private theorem exists_1151 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1151^2 ∧ 1151^2 < q ∧ q-p < 1151 :=
  ⟨1323689, 1324819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1152 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1152^2 ∧ 1152^2 < q ∧ q-p < 1152 :=
  ⟨1325977, 1327111, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1153 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1153^2 ∧ 1153^2 < q ∧ q-p < 1153 :=
  ⟨1328297, 1329437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1154 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1154^2 ∧ 1154^2 < q ∧ q-p < 1154 :=
  ⟨1330577, 1331719, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1155^2 ∧ 1155^2 < q ∧ q-p < 1155 :=
  ⟨1332913, 1334057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1156 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1156^2 ∧ 1156^2 < q ∧ q-p < 1156 :=
  ⟨1335199, 1336337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1157^2 ∧ 1157^2 < q ∧ q-p < 1157 :=
  ⟨1337507, 1338653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1158 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1158^2 ∧ 1158^2 < q ∧ q-p < 1158 :=
  ⟨1339843, 1340981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1159^2 ∧ 1159^2 < q ∧ q-p < 1159 :=
  ⟨1342153, 1343299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1160 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1160^2 ∧ 1160^2 < q ∧ q-p < 1160 :=
  ⟨1344463, 1345621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1161^2 ∧ 1161^2 < q ∧ q-p < 1161 :=
  ⟨1346827, 1347937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1162 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1162^2 ∧ 1162^2 < q ∧ q-p < 1162 :=
  ⟨1349087, 1350247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1163^2 ∧ 1163^2 < q ∧ q-p < 1163 :=
  ⟨1351439, 1352597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1164 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1164^2 ∧ 1164^2 < q ∧ q-p < 1164 :=
  ⟨1353743, 1354901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1165^2 ∧ 1165^2 < q ∧ q-p < 1165 :=
  ⟨1356169, 1357333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1166 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1166^2 ∧ 1166^2 < q ∧ q-p < 1166 :=
  ⟨1358411, 1359563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1167^2 ∧ 1167^2 < q ∧ q-p < 1167 :=
  ⟨1360747, 1361903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1168 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1168^2 ∧ 1168^2 < q ∧ q-p < 1168 :=
  ⟨1363081, 1364239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1169^2 ∧ 1169^2 < q ∧ q-p < 1169 :=
  ⟨1365431, 1366577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1170 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1170^2 ∧ 1170^2 < q ∧ q-p < 1170 :=
  ⟨1367749, 1368907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1171^2 ∧ 1171^2 < q ∧ q-p < 1171 :=
  ⟨1370093, 1371259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1172 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1172^2 ∧ 1172^2 < q ∧ q-p < 1172 :=
  ⟨1372421, 1373591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1173 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1173^2 ∧ 1173^2 < q ∧ q-p < 1173 :=
  ⟨1374787, 1375937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1174 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1174^2 ∧ 1174^2 < q ∧ q-p < 1174 :=
  ⟨1377107, 1378277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1175 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1175^2 ∧ 1175^2 < q ∧ q-p < 1175 :=
  ⟨1379461, 1380629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1176 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1176^2 ∧ 1176^2 < q ∧ q-p < 1176 :=
  ⟨1381819, 1382977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1177 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1177^2 ∧ 1177^2 < q ∧ q-p < 1177 :=
  ⟨1384171, 1385333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1178 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1178^2 ∧ 1178^2 < q ∧ q-p < 1178 :=
  ⟨1386551, 1387691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1179 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1179^2 ∧ 1179^2 < q ∧ q-p < 1179 :=
  ⟨1388873, 1390043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1180 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1180^2 ∧ 1180^2 < q ∧ q-p < 1180 :=
  ⟨1391233, 1392407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1181 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1181^2 ∧ 1181^2 < q ∧ q-p < 1181 :=
  ⟨1393607, 1394777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1182 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1182^2 ∧ 1182^2 < q ∧ q-p < 1182 :=
  ⟨1395983, 1397131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1183 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1183^2 ∧ 1183^2 < q ∧ q-p < 1183 :=
  ⟨1398323, 1399493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1184 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1184^2 ∧ 1184^2 < q ∧ q-p < 1184 :=
  ⟨1400687, 1401857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1185 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1185^2 ∧ 1185^2 < q ∧ q-p < 1185 :=
  ⟨1403057, 1404229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1186 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1186^2 ∧ 1186^2 < q ∧ q-p < 1186 :=
  ⟨1405451, 1406609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1187 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1187^2 ∧ 1187^2 < q ∧ q-p < 1187 :=
  ⟨1407811, 1408987, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1188 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1188^2 ∧ 1188^2 < q ∧ q-p < 1188 :=
  ⟨1410187, 1411369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1189 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1189^2 ∧ 1189^2 < q ∧ q-p < 1189 :=
  ⟨1412563, 1413749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1190 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1190^2 ∧ 1190^2 < q ∧ q-p < 1190 :=
  ⟨1414921, 1416109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1191 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1191^2 ∧ 1191^2 < q ∧ q-p < 1191 :=
  ⟨1417301, 1418491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1192 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1192^2 ∧ 1192^2 < q ∧ q-p < 1192 :=
  ⟨1419689, 1420879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1193 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1193^2 ∧ 1193^2 < q ∧ q-p < 1193 :=
  ⟨1422089, 1423259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1194 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1194^2 ∧ 1194^2 < q ∧ q-p < 1194 :=
  ⟨1424471, 1425649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1195 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1195^2 ∧ 1195^2 < q ∧ q-p < 1195 :=
  ⟨1426847, 1428029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1196 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1196^2 ∧ 1196^2 < q ∧ q-p < 1196 :=
  ⟨1429231, 1430419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1197 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1197^2 ∧ 1197^2 < q ∧ q-p < 1197 :=
  ⟨1431637, 1432813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1198 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1198^2 ∧ 1198^2 < q ∧ q-p < 1198 :=
  ⟨1434023, 1435219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1199 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1199^2 ∧ 1199^2 < q ∧ q-p < 1199 :=
  ⟨1436411, 1437607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1200 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1200^2 ∧ 1200^2 < q ∧ q-p < 1200 :=
  ⟨1438817, 1440011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1201 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1201^2 ∧ 1201^2 < q ∧ q-p < 1201 :=
  ⟨1441217, 1442411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1202 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1202^2 ∧ 1202^2 < q ∧ q-p < 1202 :=
  ⟨1443613, 1444811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1203^2 ∧ 1203^2 < q ∧ q-p < 1203 :=
  ⟨1446019, 1447213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1204^2 ∧ 1204^2 < q ∧ q-p < 1204 :=
  ⟨1448423, 1449619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1205^2 ∧ 1205^2 < q ∧ q-p < 1205 :=
  ⟨1450847, 1452047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1206^2 ∧ 1206^2 < q ∧ q-p < 1206 :=
  ⟨1453241, 1454441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1207^2 ∧ 1207^2 < q ∧ q-p < 1207 :=
  ⟨1455661, 1456867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1208^2 ∧ 1208^2 < q ∧ q-p < 1208 :=
  ⟨1458071, 1459277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1209^2 ∧ 1209^2 < q ∧ q-p < 1209 :=
  ⟨1460479, 1461683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1210^2 ∧ 1210^2 < q ∧ q-p < 1210 :=
  ⟨1462897, 1464101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1211^2 ∧ 1211^2 < q ∧ q-p < 1211 :=
  ⟨1465351, 1466533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1212^2 ∧ 1212^2 < q ∧ q-p < 1212 :=
  ⟨1467749, 1468949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1213^2 ∧ 1213^2 < q ∧ q-p < 1213 :=
  ⟨1470187, 1471397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1214^2 ∧ 1214^2 < q ∧ q-p < 1214 :=
  ⟨1472599, 1473803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1215^2 ∧ 1215^2 < q ∧ q-p < 1215 :=
  ⟨1475017, 1476227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1216^2 ∧ 1216^2 < q ∧ q-p < 1216 :=
  ⟨1477457, 1478663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1217^2 ∧ 1217^2 < q ∧ q-p < 1217 :=
  ⟨1479883, 1481099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1218^2 ∧ 1218^2 < q ∧ q-p < 1218 :=
  ⟨1482319, 1483529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1219^2 ∧ 1219^2 < q ∧ q-p < 1219 :=
  ⟨1484803, 1486003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1220^2 ∧ 1220^2 < q ∧ q-p < 1220 :=
  ⟨1487197, 1488413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1221^2 ∧ 1221^2 < q ∧ q-p < 1221 :=
  ⟨1489627, 1490843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1222^2 ∧ 1222^2 < q ∧ q-p < 1222 :=
  ⟨1492087, 1493291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1223^2 ∧ 1223^2 < q ∧ q-p < 1223 :=
  ⟨1494539, 1495751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1224^2 ∧ 1224^2 < q ∧ q-p < 1224 :=
  ⟨1497019, 1498213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1225^2 ∧ 1225^2 < q ∧ q-p < 1225 :=
  ⟨1499419, 1500643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1226^2 ∧ 1226^2 < q ∧ q-p < 1226 :=
  ⟨1501873, 1503091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1227^2 ∧ 1227^2 < q ∧ q-p < 1227 :=
  ⟨1504339, 1505563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1228^2 ∧ 1228^2 < q ∧ q-p < 1228 :=
  ⟨1506779, 1507993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1229^2 ∧ 1229^2 < q ∧ q-p < 1229 :=
  ⟨1509269, 1510469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1230^2 ∧ 1230^2 < q ∧ q-p < 1230 :=
  ⟨1511723, 1512923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1231^2 ∧ 1231^2 < q ∧ q-p < 1231 :=
  ⟨1514147, 1515377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1232^2 ∧ 1232^2 < q ∧ q-p < 1232 :=
  ⟨1516607, 1517837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1233^2 ∧ 1233^2 < q ∧ q-p < 1233 :=
  ⟨1519097, 1520291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1234^2 ∧ 1234^2 < q ∧ q-p < 1234 :=
  ⟨1521547, 1522769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1235^2 ∧ 1235^2 < q ∧ q-p < 1235 :=
  ⟨1524007, 1525229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1236^2 ∧ 1236^2 < q ∧ q-p < 1236 :=
  ⟨1526521, 1527703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1237^2 ∧ 1237^2 < q ∧ q-p < 1237 :=
  ⟨1528937, 1530173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1238^2 ∧ 1238^2 < q ∧ q-p < 1238 :=
  ⟨1531447, 1532647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1239^2 ∧ 1239^2 < q ∧ q-p < 1239 :=
  ⟨1533899, 1535123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1240^2 ∧ 1240^2 < q ∧ q-p < 1240 :=
  ⟨1536373, 1537607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1241^2 ∧ 1241^2 < q ∧ q-p < 1241 :=
  ⟨1538851, 1540087, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1242^2 ∧ 1242^2 < q ∧ q-p < 1242 :=
  ⟨1541333, 1542571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1243^2 ∧ 1243^2 < q ∧ q-p < 1243 :=
  ⟨1543819, 1545059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1244^2 ∧ 1244^2 < q ∧ q-p < 1244 :=
  ⟨1546297, 1547537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1245^2 ∧ 1245^2 < q ∧ q-p < 1245 :=
  ⟨1548787, 1550027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1246^2 ∧ 1246^2 < q ∧ q-p < 1246 :=
  ⟨1551289, 1552517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1247^2 ∧ 1247^2 < q ∧ q-p < 1247 :=
  ⟨1553771, 1555013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1248^2 ∧ 1248^2 < q ∧ q-p < 1248 :=
  ⟨1556263, 1557509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1249^2 ∧ 1249^2 < q ∧ q-p < 1249 :=
  ⟨1558759, 1560007, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1250^2 ∧ 1250^2 < q ∧ q-p < 1250 :=
  ⟨1561267, 1562513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1251^2 ∧ 1251^2 < q ∧ q-p < 1251 :=
  ⟨1563773, 1565009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1252^2 ∧ 1252^2 < q ∧ q-p < 1252 :=
  ⟨1566263, 1567513, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1253^2 ∧ 1253^2 < q ∧ q-p < 1253 :=
  ⟨1568867, 1570043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1254^2 ∧ 1254^2 < q ∧ q-p < 1254 :=
  ⟨1571287, 1572521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1255^2 ∧ 1255^2 < q ∧ q-p < 1255 :=
  ⟨1573799, 1575029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1256^2 ∧ 1256^2 < q ∧ q-p < 1256 :=
  ⟨1576321, 1577539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1257^2 ∧ 1257^2 < q ∧ q-p < 1257 :=
  ⟨1578803, 1580053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1258^2 ∧ 1258^2 < q ∧ q-p < 1258 :=
  ⟨1581317, 1582573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1259^2 ∧ 1259^2 < q ∧ q-p < 1259 :=
  ⟨1583837, 1585093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1260^2 ∧ 1260^2 < q ∧ q-p < 1260 :=
  ⟨1586371, 1587611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1261^2 ∧ 1261^2 < q ∧ q-p < 1261 :=
  ⟨1588877, 1590131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1262^2 ∧ 1262^2 < q ∧ q-p < 1262 :=
  ⟨1591397, 1592653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1263^2 ∧ 1263^2 < q ∧ q-p < 1263 :=
  ⟨1593931, 1595173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1264^2 ∧ 1264^2 < q ∧ q-p < 1264 :=
  ⟨1596451, 1597699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1265^2 ∧ 1265^2 < q ∧ q-p < 1265 :=
  ⟨1598999, 1600241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1266^2 ∧ 1266^2 < q ∧ q-p < 1266 :=
  ⟨1601503, 1602761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1267^2 ∧ 1267^2 < q ∧ q-p < 1267 :=
  ⟨1604051, 1605299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1268^2 ∧ 1268^2 < q ∧ q-p < 1268 :=
  ⟨1606597, 1607831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1269^2 ∧ 1269^2 < q ∧ q-p < 1269 :=
  ⟨1609109, 1610369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1270^2 ∧ 1270^2 < q ∧ q-p < 1270 :=
  ⟨1611667, 1612903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1271^2 ∧ 1271^2 < q ∧ q-p < 1271 :=
  ⟨1614187, 1615447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1272^2 ∧ 1272^2 < q ∧ q-p < 1272 :=
  ⟨1616723, 1617989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1273^2 ∧ 1273^2 < q ∧ q-p < 1273 :=
  ⟨1619281, 1620539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1274^2 ∧ 1274^2 < q ∧ q-p < 1274 :=
  ⟨1621819, 1623077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1275^2 ∧ 1275^2 < q ∧ q-p < 1275 :=
  ⟨1624361, 1625629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1276^2 ∧ 1276^2 < q ∧ q-p < 1276 :=
  ⟨1626923, 1628177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1277^2 ∧ 1277^2 < q ∧ q-p < 1277 :=
  ⟨1629541, 1630763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1278^2 ∧ 1278^2 < q ∧ q-p < 1278 :=
  ⟨1632047, 1633319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1279^2 ∧ 1279^2 < q ∧ q-p < 1279 :=
  ⟨1634593, 1635863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1280^2 ∧ 1280^2 < q ∧ q-p < 1280 :=
  ⟨1637161, 1638431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1281^2 ∧ 1281^2 < q ∧ q-p < 1281 :=
  ⟨1639699, 1640971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1282^2 ∧ 1282^2 < q ∧ q-p < 1282 :=
  ⟨1642259, 1643539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1283^2 ∧ 1283^2 < q ∧ q-p < 1283 :=
  ⟨1644823, 1646101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1284^2 ∧ 1284^2 < q ∧ q-p < 1284 :=
  ⟨1647439, 1648697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1285^2 ∧ 1285^2 < q ∧ q-p < 1285 :=
  ⟨1649959, 1651229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1286^2 ∧ 1286^2 < q ∧ q-p < 1286 :=
  ⟨1652569, 1653853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1287^2 ∧ 1287^2 < q ∧ q-p < 1287 :=
  ⟨1655099, 1656383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1288^2 ∧ 1288^2 < q ∧ q-p < 1288 :=
  ⟨1657673, 1658957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1289^2 ∧ 1289^2 < q ∧ q-p < 1289 :=
  ⟨1660261, 1661549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1290^2 ∧ 1290^2 < q ∧ q-p < 1290 :=
  ⟨1662833, 1664101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1291^2 ∧ 1291^2 < q ∧ q-p < 1291 :=
  ⟨1665421, 1666711, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1292^2 ∧ 1292^2 < q ∧ q-p < 1292 :=
  ⟨1668001, 1669279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1293^2 ∧ 1293^2 < q ∧ q-p < 1293 :=
  ⟨1670623, 1671907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1294^2 ∧ 1294^2 < q ∧ q-p < 1294 :=
  ⟨1673167, 1674437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1295^2 ∧ 1295^2 < q ∧ q-p < 1295 :=
  ⟨1675747, 1677031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1296^2 ∧ 1296^2 < q ∧ q-p < 1296 :=
  ⟨1678337, 1679627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1297^2 ∧ 1297^2 < q ∧ q-p < 1297 :=
  ⟨1680961, 1682237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1298^2 ∧ 1298^2 < q ∧ q-p < 1298 :=
  ⟨1683553, 1684829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1299^2 ∧ 1299^2 < q ∧ q-p < 1299 :=
  ⟨1686133, 1687421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1300^2 ∧ 1300^2 < q ∧ q-p < 1300 :=
  ⟨1688741, 1690009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1151_1175 (k : ℕ) (hlo : 1151 ≤ k) (hhi : k ≤ 1175) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 1150 < k → k ≤ 1300 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1300 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1151 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1

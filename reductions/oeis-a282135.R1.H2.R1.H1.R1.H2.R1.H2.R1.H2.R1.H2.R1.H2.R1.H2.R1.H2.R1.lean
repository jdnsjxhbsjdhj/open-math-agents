import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1351 (cases in [1202, 1351]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1202 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1202 :=
  ⟨3, 1198, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1203 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1203 :=
  ⟨1, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1204 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1204 :=
  ⟨2, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1205 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1205 :=
  ⟨3, 1201, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1206 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1206 :=
  ⟨1, 1204, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1207 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1207 :=
  ⟨2, 1204, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1208 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1208 :=
  ⟨3, 1204, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1209 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1209 :=
  ⟨1, 1207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1210 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1210 :=
  ⟨1, 1208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1211 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1211 :=
  ⟨2, 1208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1212 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1212 :=
  ⟨3, 1208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1213 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1213 :=
  ⟨5, 1207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1214 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1214 :=
  ⟨5, 1208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1215 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1215 :=
  ⟨1, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1216 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1216 :=
  ⟨2, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1217 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1217 :=
  ⟨3, 1213, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1218 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1218 :=
  ⟨10, 1207, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1219 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1219 :=
  ⟨1, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1220 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1220 :=
  ⟨2, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1221 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1221 :=
  ⟨3, 1217, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1222 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1222 :=
  ⟨13, 1208, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1223 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1223 :=
  ⟨1, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1224 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1224 :=
  ⟨2, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1225 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1225 :=
  ⟨3, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1226 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1226 :=
  ⟨1, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1227 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1227 :=
  ⟨2, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1228 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1228 :=
  ⟨3, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1229 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1229 :=
  ⟨7, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1230 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1230 :=
  ⟨5, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1231 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1231 :=
  ⟨6, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1232 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1232 :=
  ⟨7, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1233 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1233 :=
  ⟨11, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1234 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1234 :=
  ⟨12, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1235 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1235 :=
  ⟨10, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1236 :=
  ⟨11, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1237 :=
  ⟨12, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1238 :=
  ⟨13, 1224, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1239 :=
  ⟨17, 1221, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1240 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1240 :=
  ⟨1, 1238, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1241 :=
  ⟨2, 1238, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1242 :=
  ⟨3, 1238, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1243 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1243 :=
  ⟨1, 1241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1244 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1244 :=
  ⟨1, 1242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1245 :=
  ⟨2, 1242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1246 :=
  ⟨3, 1242, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1247 :=
  ⟨5, 1241, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1248 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1248 :=
  ⟨1, 1246, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1249 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1249 :=
  ⟨1, 1247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1250 :=
  ⟨2, 1247, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1251 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1251 :=
  ⟨1, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1252 :=
  ⟨2, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1253 :=
  ⟨3, 1249, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1254 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1254 :=
  ⟨1, 1252, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1255 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1255 :=
  ⟨1, 1253, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1256 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1256 :=
  ⟨1, 1254, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1257 :=
  ⟨2, 1254, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1258 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1258 :=
  ⟨1, 1256, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1259 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1259 :=
  ⟨1, 1257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1260 :=
  ⟨2, 1257, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1261 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1261 :=
  ⟨1, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1262 :=
  ⟨2, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1263 :=
  ⟨3, 1259, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1264 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1264 :=
  ⟨1, 1262, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1265 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1265 :=
  ⟨1, 1263, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1266 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1266 :=
  ⟨1, 1264, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1267 :=
  ⟨2, 1264, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1268 :=
  ⟨3, 1264, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1269 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1269 :=
  ⟨1, 1267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1270 :=
  ⟨2, 1267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1271 :=
  ⟨3, 1267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1272 :=
  ⟨7, 1264, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1273 :=
  ⟨5, 1267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1274 :=
  ⟨6, 1267, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1275 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1275 :=
  ⟨1, 1273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1276 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1276 :=
  ⟨1, 1274, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1277 :=
  ⟨2, 1274, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1278 :=
  ⟨3, 1274, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1279 :=
  ⟨5, 1273, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1280 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1280 :=
  ⟨1, 1278, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1281 :=
  ⟨2, 1278, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1282 :=
  ⟨3, 1278, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1283 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1283 :=
  ⟨1, 1281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1284 :=
  ⟨2, 1281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1285 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1285 :=
  ⟨1, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1286 :=
  ⟨2, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1287 :=
  ⟨3, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1288 :=
  ⟨6, 1281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1289 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1289 :=
  ⟨1, 1287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1290 :=
  ⟨2, 1287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1291 :=
  ⟨3, 1287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1292 :=
  ⟨10, 1281, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1293 :=
  ⟨5, 1287, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1294 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1294 :=
  ⟨1, 1292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1295 :=
  ⟨2, 1292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1296 :=
  ⟨3, 1292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1297 :=
  ⟨13, 1283, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1298 :=
  ⟨5, 1292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1299 :=
  ⟨6, 1292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1300 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1300 :=
  ⟨1, 1298, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1301 :=
  ⟨2, 1298, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1302 :=
  ⟨3, 1298, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1303 :=
  ⟨10, 1292, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1304 :=
  ⟨1, 1302, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1305 :=
  ⟨1, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1306 :=
  ⟨1, 1304, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1307 :=
  ⟨2, 1304, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1308 :=
  ⟨1, 1306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1309 :=
  ⟨2, 1306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1310 :=
  ⟨1, 1308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1311 :=
  ⟨2, 1308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1312 :=
  ⟨3, 1308, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1313 :=
  ⟨6, 1306, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1314 :=
  ⟨1, 1312, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1315 :=
  ⟨1, 1313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1316 :=
  ⟨2, 1313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1317 :=
  ⟨3, 1313, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1318 :=
  ⟨1, 1316, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1319 :=
  ⟨1, 1317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1320 :=
  ⟨2, 1317, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1321 :=
  ⟨1, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1322 :=
  ⟨2, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1323 :=
  ⟨3, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1324 :=
  ⟨1, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1325 :=
  ⟨2, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1326 :=
  ⟨1, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1327 :=
  ⟨2, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1328 :=
  ⟨3, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1329 :=
  ⟨6, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1330 :=
  ⟨5, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1331 :=
  ⟨6, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1332 :=
  ⟨7, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1333 :=
  ⟨10, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1334 :=
  ⟨11, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1335 :=
  ⟨10, 1324, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1336 :=
  ⟨1, 1334, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1337 :=
  ⟨2, 1334, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1338 :=
  ⟨3, 1334, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1339 :=
  ⟨16, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1340 :=
  ⟨5, 1334, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1341 :=
  ⟨1, 1339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1342 :=
  ⟨2, 1339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1343 :=
  ⟨3, 1339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1344 :=
  ⟨21, 1322, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1345 :=
  ⟨5, 1339, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1346 :=
  ⟨1, 1344, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1347 :=
  ⟨2, 1344, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1348 :=
  ⟨1, 1346, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1349 :=
  ⟨1, 1347, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1350 :=
  ⟨1, 1348, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1351 :=
  ⟨2, 1348, by norm_num, by norm_num, by norm_num⟩

private theorem block_1202_1226 (k : ℕ) (hlo : 1202 ≤ k) (hhi : k ≤ 1226) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1226
private theorem block_1227_1251 (k : ℕ) (hlo : 1227 ≤ k) (hhi : k ≤ 1251) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1251
private theorem block_1252_1276 (k : ℕ) (hlo : 1252 ≤ k) (hhi : k ≤ 1276) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1276
private theorem block_1277_1301 (k : ℕ) (hlo : 1277 ≤ k) (hhi : k ≤ 1301) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1301
private theorem block_1302_1326 (k : ℕ) (hlo : 1302 ≤ k) (hhi : k ≤ 1326) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1326
private theorem block_1327_1351 (k : ℕ) (hlo : 1327 ≤ k) (hhi : k ≤ 1351) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1351

private theorem of_range (k : ℕ) (hlo : 1202 ≤ k) (hN : k ≤ 1351) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 1227 with h1227 | h1227
  · exact block_1202_1226 k hlo (Nat.lt_succ_iff.mp h1227)
  rcases Nat.lt_or_ge k 1252 with h1252 | h1252
  · exact block_1227_1251 k h1227 (Nat.lt_succ_iff.mp h1252)
  rcases Nat.lt_or_ge k 1277 with h1277 | h1277
  · exact block_1252_1276 k h1252 (Nat.lt_succ_iff.mp h1277)
  rcases Nat.lt_or_ge k 1302 with h1302 | h1302
  · exact block_1277_1301 k h1277 (Nat.lt_succ_iff.mp h1302)
  rcases Nat.lt_or_ge k 1327 with h1327 | h1327
  · exact block_1302_1326 k h1302 (Nat.lt_succ_iff.mp h1327)
  exact block_1327_1351 k h1327 hN

def H1 : Prop := ∀ k : ℕ, 1201 < k → k ≤ 1351 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 1351 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1202 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1351
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154800.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1384 (cases in [1235, 1384]). -/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1235 (hp : ¬ (7409).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1235 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1232, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1236 (hp : ¬ (7415).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1236 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1237 (hp : ¬ (7421).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1237 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1238 (hp : ¬ (7427).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1238 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1239 (hp : ¬ (7433).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1239 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7433) hp
private theorem exists_1240 (hp : ¬ (7439).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1240 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1235, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1241 (hp : ¬ (7445).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1241 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1236, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1242 (hp : ¬ (7451).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1242 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7451) hp
private theorem exists_1243 (hp : ¬ (7457).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1243 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7457) hp
private theorem exists_1244 (hp : ¬ (7463).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1244 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1245 (hp : ¬ (7469).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1245 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1246 (hp : ¬ (7475).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1246 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1243, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1247 (hp : ¬ (7481).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1247 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7481) hp
private theorem exists_1248 (hp : ¬ (7487).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1248 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7487) hp
private theorem exists_1249 (hp : ¬ (7493).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1249 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1250 (hp : ¬ (7499).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1250 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7499) hp
private theorem exists_1251 (hp : ¬ (7505).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1251 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1248, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1252 (hp : ¬ (7511).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1252 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1253 (hp : ¬ (7517).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1253 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7517) hp
private theorem exists_1254 (hp : ¬ (7523).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1254 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7523) hp
private theorem exists_1255 (hp : ¬ (7529).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1255 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7529) hp
private theorem exists_1256 (hp : ¬ (7535).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1256 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1251, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1257 (hp : ¬ (7541).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1257 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7541) hp
private theorem exists_1258 (hp : ¬ (7547).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1258 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7547) hp
private theorem exists_1259 (hp : ¬ (7553).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1259 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1258, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1260 (hp : ¬ (7559).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1260 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7559) hp
private theorem exists_1261 (hp : ¬ (7565).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1261 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1262 (hp : ¬ (7571).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1262 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1260, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1263 (hp : ¬ (7577).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1263 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7577) hp
private theorem exists_1264 (hp : ¬ (7583).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1264 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7583) hp
private theorem exists_1265 (hp : ¬ (7589).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1265 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7589) hp
private theorem exists_1266 (hp : ¬ (7595).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1266 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1267 (hp : ¬ (7601).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1267 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1265, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1268 (hp : ¬ (7607).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1268 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7607) hp
private theorem exists_1269 (hp : ¬ (7613).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1269 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1270 (hp : ¬ (7619).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1270 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1267, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1271 (hp : ¬ (7625).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1271 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1272 (hp : ¬ (7631).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1272 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1273 (hp : ¬ (7637).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1273 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1274 (hp : ¬ (7643).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1274 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7643) hp
private theorem exists_1275 (hp : ¬ (7649).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1275 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7649) hp
private theorem exists_1276 (hp : ¬ (7655).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1276 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1277 (hp : ¬ (7661).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1277 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1278 (hp : ¬ (7667).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1278 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1273, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1279 (hp : ¬ (7673).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1279 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7673) hp
private theorem exists_1280 (hp : ¬ (7679).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1280 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1281 (hp : ¬ (7685).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1281 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1282 (hp : ¬ (7691).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1282 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7691) hp
private theorem exists_1283 (hp : ¬ (7697).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1283 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1281, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1284 (hp : ¬ (7703).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1284 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7703) hp
private theorem exists_1285 (hp : ¬ (7709).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1285 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1286 (hp : ¬ (7715).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1286 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1283, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1287 (hp : ¬ (7721).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1287 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1286, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1288 (hp : ¬ (7727).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1288 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7727) hp
private theorem exists_1289 (hp : ¬ (7733).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1289 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1290 (hp : ¬ (7739).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1290 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1291 (hp : ¬ (7745).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1291 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1292 (hp : ¬ (7751).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1292 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1293 (hp : ¬ (7757).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1293 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7757) hp
private theorem exists_1294 (hp : ¬ (7763).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1294 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1295 (hp : ¬ (7769).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1295 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1296 (hp : ¬ (7775).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1296 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1297 (hp : ¬ (7781).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1297 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1298 (hp : ¬ (7787).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1298 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1299 (hp : ¬ (7793).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1299 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7793) hp
private theorem exists_1300 (hp : ¬ (7799).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1300 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1301 (hp : ¬ (7805).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1301 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 (hp : ¬ (7811).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1302 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1292, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 (hp : ¬ (7817).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1303 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7817) hp
private theorem exists_1304 (hp : ¬ (7823).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1304 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7823) hp
private theorem exists_1305 (hp : ¬ (7829).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1305 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7829) hp
private theorem exists_1306 (hp : ¬ (7835).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1306 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨13, 1293, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (hp : ¬ (7841).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1307 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7841) hp
private theorem exists_1308 (hp : ¬ (7847).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1308 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (hp : ¬ (7853).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1309 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7853) hp
private theorem exists_1310 (hp : ¬ (7859).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1310 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨12, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (hp : ¬ (7865).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1311 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨13, 1298, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 (hp : ¬ (7871).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1312 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (hp : ¬ (7877).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1313 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7877) hp
private theorem exists_1314 (hp : ¬ (7883).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1314 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7883) hp
private theorem exists_1315 (hp : ¬ (7889).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1315 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 (hp : ¬ (7895).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1316 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (hp : ¬ (7901).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1317 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7901) hp
private theorem exists_1318 (hp : ¬ (7907).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1318 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7907) hp
private theorem exists_1319 (hp : ¬ (7913).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1319 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1313, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 (hp : ¬ (7919).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1320 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7919) hp
private theorem exists_1321 (hp : ¬ (7925).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1321 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 (hp : ¬ (7931).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1322 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1321, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (hp : ¬ (7937).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1323 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7937) hp
private theorem exists_1324 (hp : ¬ (7943).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1324 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1322, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 (hp : ¬ (7949).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1325 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 7949) hp
private theorem exists_1326 (hp : ¬ (7955).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1326 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 (hp : ¬ (7961).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1327 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 (hp : ¬ (7967).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1328 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 (hp : ¬ (7973).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1329 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 (hp : ¬ (7979).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1330 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 (hp : ¬ (7985).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1331 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1325, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 (hp : ¬ (7991).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1332 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1327, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 (hp : ¬ (7997).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1333 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 (hp : ¬ (8003).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1334 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1332, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 (hp : ¬ (8009).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1335 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8009) hp
private theorem exists_1336 (hp : ¬ (8015).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1336 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1335, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 (hp : ¬ (8021).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1337 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 (hp : ¬ (8027).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1338 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 (hp : ¬ (8033).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1339 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 (hp : ¬ (8039).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1340 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8039) hp
private theorem exists_1341 (hp : ¬ (8045).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1341 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 (hp : ¬ (8051).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1342 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1336, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 (hp : ¬ (8057).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1343 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1342, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 (hp : ¬ (8063).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1344 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 (hp : ¬ (8069).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1345 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8069) hp
private theorem exists_1346 (hp : ¬ (8075).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1346 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1343, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 (hp : ¬ (8081).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1347 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8081) hp
private theorem exists_1348 (hp : ¬ (8087).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1348 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8087) hp
private theorem exists_1349 (hp : ¬ (8093).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1349 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8093) hp
private theorem exists_1350 (hp : ¬ (8099).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1350 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 (hp : ¬ (8105).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1351 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 (hp : ¬ (8111).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1352 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8111) hp
private theorem exists_1353 (hp : ¬ (8117).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1353 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8117) hp
private theorem exists_1354 (hp : ¬ (8123).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1354 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8123) hp
private theorem exists_1355 (hp : ¬ (8129).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1355 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 (hp : ¬ (8135).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1356 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 (hp : ¬ (8141).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1357 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 (hp : ¬ (8147).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1358 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8147) hp
private theorem exists_1359 (hp : ¬ (8153).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1359 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨11, 1348, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 (hp : ¬ (8159).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1360 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1350, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 (hp : ¬ (8165).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1361 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 (hp : ¬ (8171).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1362 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8171) hp
private theorem exists_1363 (hp : ¬ (8177).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1363 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1361, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 (hp : ¬ (8183).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1364 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 (hp : ¬ (8189).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1365 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1363, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 (hp : ¬ (8195).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1366 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 (hp : ¬ (8201).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1367 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 (hp : ¬ (8207).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1368 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1365, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 (hp : ¬ (8213).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1369 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1368, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 (hp : ¬ (8219).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1370 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8219) hp
private theorem exists_1371 (hp : ¬ (8225).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1371 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 (hp : ¬ (8231).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1372 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8231) hp
private theorem exists_1373 (hp : ¬ (8237).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1373 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8237) hp
private theorem exists_1374 (hp : ¬ (8243).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1374 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8243) hp
private theorem exists_1375 (hp : ¬ (8249).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1375 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 (hp : ¬ (8255).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1376 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1370, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 (hp : ¬ (8261).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1377 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1372, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 (hp : ¬ (8267).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1378 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1377, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 (hp : ¬ (8273).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1379 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8273) hp
private theorem exists_1380 (hp : ¬ (8279).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1380 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 (hp : ¬ (8285).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1381 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1378, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 (hp : ¬ (8291).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1382 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8291) hp
private theorem exists_1383 (hp : ¬ (8297).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1383 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8297) hp
private theorem exists_1384 (hp : ¬ (8303).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1384 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1235_1259 (k : ℕ) (hlo : 1235 ≤ k) (hhi : k ≤ 1259) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1255 h0
  · exact exists_1256 h0
  · exact exists_1257 h0
  · exact exists_1258 h0
  · exact exists_1259 h0
private theorem block_1260_1284 (k : ℕ) (hlo : 1260 ≤ k) (hhi : k ≤ 1284) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1280 h0
  · exact exists_1281 h0
  · exact exists_1282 h0
  · exact exists_1283 h0
  · exact exists_1284 h0
private theorem block_1285_1309 (k : ℕ) (hlo : 1285 ≤ k) (hhi : k ≤ 1309) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1306 h0
  · exact exists_1307 h0
  · exact exists_1308 h0
  · exact exists_1309 h0
private theorem block_1310_1334 (k : ℕ) (hlo : 1310 ≤ k) (hhi : k ≤ 1334) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1331 h0
  · exact exists_1332 h0
  · exact exists_1333 h0
  · exact exists_1334 h0
private theorem block_1335_1359 (k : ℕ) (hlo : 1335 ≤ k) (hhi : k ≤ 1359) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1356 h0
  · exact exists_1357 h0
  · exact exists_1358 h0
  · exact exists_1359 h0
private theorem block_1360_1384 (k : ℕ) (hlo : 1360 ≤ k) (hhi : k ≤ 1384) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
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
  · exact exists_1381 h0
  · exact exists_1382 h0
  · exact exists_1383 h0
  · exact exists_1384 h0

private theorem of_range (k : ℕ) (hlo : 1235 ≤ k) (hN : k ≤ 1384) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 1260 with h1260 | h1260
  · exact block_1235_1259 k hlo (Nat.lt_succ_iff.mp h1260) h0
  rcases Nat.lt_or_ge k 1285 with h1285 | h1285
  · exact block_1260_1284 k h1260 (Nat.lt_succ_iff.mp h1285) h0
  rcases Nat.lt_or_ge k 1310 with h1310 | h1310
  · exact block_1285_1309 k h1285 (Nat.lt_succ_iff.mp h1310) h0
  rcases Nat.lt_or_ge k 1335 with h1335 | h1335
  · exact block_1310_1334 k h1310 (Nat.lt_succ_iff.mp h1335) h0
  rcases Nat.lt_or_ge k 1360 with h1360 | h1360
  · exact block_1335_1359 k h1335 (Nat.lt_succ_iff.mp h1360) h0
  exact block_1360_1384 k h1360 hN h0

def H1 : Prop := ∀ k : ℕ, 1234 < k → k ≤ 1384 → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop := ∀ k : ℕ, 1384 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 1235 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1384
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

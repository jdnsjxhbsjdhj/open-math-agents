import OMAReductions.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a083396.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1350 (cases in [1201, 1350]). -/

namespace OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1201 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1201) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1202 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1202) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1203 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1203) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1204 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1204) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1205 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1205) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1206 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1206) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1207 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1207) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1208 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1208) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1209 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1209) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1210 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1210) :=
  ⟨1343, ⟨17, 79, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1211 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1211) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1212 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1212) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1213 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1213) :=
  ⟨713, ⟨23, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1214 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1214) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1215 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1215) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1216 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1216) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1217 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1217) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1218 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1218) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1219 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1219) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1220 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1220) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1221 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1221) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1222 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1222) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1223 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1223) :=
  ⟨703, ⟨19, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1224 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1224) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1225 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1225) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1226 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1226) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1227 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1227) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1228 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1228) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1229 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1229) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1230 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1230) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1231 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1231) :=
  ⟨2867, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨73, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1232 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1232) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1233 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1233) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1234 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1234) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1235 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1235) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1236 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1236) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1237 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1237) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1238 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1238) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1239 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1239) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1240 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1240) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1241 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1241) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1242 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1242) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1243 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1243) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1244 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1244) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1245 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1245) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1246 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1246) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1247 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1247) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1248 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1248) :=
  ⟨737, ⟨11, 67, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1249 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1249) :=
  ⟨629, ⟨17, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1250 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1250) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1251 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1251) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1252 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1252) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1253 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1253) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1254 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1254) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1255 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1255) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1256 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1256) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1257 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1257) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1258 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1258) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1259 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1259) :=
  ⟨913, ⟨11, 83, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1260 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1260) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1261 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1261) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1262 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1262) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1263 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1263) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1264 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1264) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1265 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1265) :=
  ⟨703, ⟨19, 37, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1266 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1266) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1267 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1267) :=
  ⟨377, ⟨13, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1268 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1268) :=
  ⟨517, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1269 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1269) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1270 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1270) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1271 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1271) :=
  ⟨451, ⟨11, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1272 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1272) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1273 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1273) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1274 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1274) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1275 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1275) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1276 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1276) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1277 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1277) :=
  ⟨517, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1278 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1278) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1279 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1279) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1280 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1280) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1281 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1281) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1282 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1282) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1283 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1283) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1284 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1284) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1285 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1285) :=
  ⟨341, ⟨11, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1286 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1286) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1287 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1287) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1288 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1288) :=
  ⟨551, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1289 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1289) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1290 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1290) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1291 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1291) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1292 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1292) :=
  ⟨649, ⟨11, 59, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1293 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1293) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1294 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1294) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1295 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1295) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1296 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1296) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1297 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1297) :=
  ⟨533, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1298 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1298) :=
  ⟨697, ⟨17, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1299 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1299) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1300 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1300) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1301 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1301) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1302 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1302) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1303 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1303) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1304 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1304) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1305 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1305) :=
  ⟨517, ⟨11, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1306 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1306) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1307 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1307) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1308 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1308) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1309 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1309) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1310 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1310) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1311 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1311) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1312 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1312) :=
  ⟨299, ⟨13, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 79, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1313 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1313) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1314 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1314) :=
  ⟨253, ⟨11, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1315 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1315) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1316 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1316) :=
  ⟨361, ⟨19, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1317 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1317) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1318 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1318) :=
  ⟨767, ⟨13, 59, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1319 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1319) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1320 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1320) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1321 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1321) :=
  ⟨1007, ⟨19, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 89, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1322 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1322) :=
  ⟨169, ⟨13, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1323 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1323) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1324 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1324) :=
  ⟨689, ⟨13, 53, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1325 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1325) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1326 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1326) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1327 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1327) :=
  ⟨473, ⟨11, 43, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1328 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1328) :=
  ⟨493, ⟨17, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1329 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1329) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨47, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1330 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1330) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1331 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1331) :=
  ⟨391, ⟨17, 23, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1332 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1332) :=
  ⟨247, ⟨13, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1333 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1333) :=
  ⟨35, ⟨5, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1334 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1334) :=
  ⟨403, ⟨13, 31, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 83, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1335 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1335) :=
  ⟨143, ⟨11, 13, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨29, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1336 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1336) :=
  ⟨209, ⟨11, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1337 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1337) :=
  ⟨319, ⟨11, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1338 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1338) :=
  ⟨25, ⟨5, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1339 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1339) :=
  ⟨803, ⟨11, 73, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨59, 59, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1340 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1340) :=
  ⟨21, ⟨3, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1341 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1341) :=
  ⟨551, ⟨19, 29, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1342 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1342) :=
  ⟨323, ⟨17, 19, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨31, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1343 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1343) :=
  ⟨15, ⟨3, 5, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1344 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1344) :=
  ⟨121, ⟨11, 11, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 53, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1345 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1345) :=
  ⟨221, ⟨13, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 71, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1346 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1346) :=
  ⟨9, ⟨3, 3, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 73, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1347 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1347) :=
  ⟨187, ⟨11, 17, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨43, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1348 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1348) :=
  ⟨893, ⟨19, 47, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨37, 97, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1349 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1349) :=
  ⟨49, ⟨7, 7, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨41, 67, by norm_num, by norm_num, by norm_num, by decide⟩⟩
private theorem exists_1350 :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * 1350) :=
  ⟨533, ⟨13, 41, by norm_num, by norm_num, by norm_num, by decide⟩, ⟨53, 61, by norm_num, by norm_num, by norm_num, by decide⟩⟩

private theorem block_1201_1225 (k : ℕ) (hlo : 1201 ≤ k) (hhi : k ≤ 1225) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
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
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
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
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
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
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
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
private theorem block_1301_1325 (k : ℕ) (hlo : 1301 ≤ k) (hhi : k ≤ 1325) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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
private theorem block_1326_1350 (k : ℕ) (hlo : 1326 ≤ k) (hhi : k ≤ 1350) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 1201 ≤ k) (hN : k ≤ 1350) :
    ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k) := by
  rcases Nat.lt_or_ge k 1226 with h1226 | h1226
  · exact block_1201_1225 k hlo (Nat.lt_succ_iff.mp h1226)
  rcases Nat.lt_or_ge k 1251 with h1251 | h1251
  · exact block_1226_1250 k h1226 (Nat.lt_succ_iff.mp h1251)
  rcases Nat.lt_or_ge k 1276 with h1276 | h1276
  · exact block_1251_1275 k h1251 (Nat.lt_succ_iff.mp h1276)
  rcases Nat.lt_or_ge k 1301 with h1301 | h1301
  · exact block_1276_1300 k h1276 (Nat.lt_succ_iff.mp h1301)
  rcases Nat.lt_or_ge k 1326 with h1326 | h1326
  · exact block_1301_1325 k h1301 (Nat.lt_succ_iff.mp h1326)
  exact block_1326_1350 k h1326 hN

def H1 : Prop := ∀ k : ℕ, 1200 < k → k ≤ 1350 → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

def H2 : Prop := ∀ k : ℕ, 1350 < k → ∃ n : ℕ, OMA.S_oeis_a083396.IsBrilliant n ∧ OMA.S_oeis_a083396.IsBrilliant (n + 2 * k)

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1201 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1350
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a083396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

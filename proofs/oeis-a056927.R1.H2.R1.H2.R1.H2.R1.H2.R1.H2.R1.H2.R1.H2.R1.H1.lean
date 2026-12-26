import OMAReductions.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @AlanCostanza
-- Source of the statement: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a056927.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Independent finite prime witnesses for each odd m.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a056927_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  change ∀ m : ℕ, 1113 < m → m ≤ 1263 → Odd m → ∃ p : ℕ, m ^ 2 < p ∧ p < (m + 1) ^ 2 ∧ Nat.Prime p
  intro m hlo hhi hodd
  rcases hodd with ⟨k, hk⟩
  have hklo : 557 ≤ k := by omega
  have hkhi : k ≤ 631 := by omega
  subst m
  interval_cases k
  · exact ⟨1243271, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1247693, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1252177, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1256659, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1261133, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1265639, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1270141, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1274671, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1279163, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1283701, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1288247, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1292783, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1301887, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1306451, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1311029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1315621, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1320211, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1324819, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1329437, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1334057, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1338653, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1343299, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1347937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1352597, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1357333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361903, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1366577, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1371259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1375937, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1380629, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1385333, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1390043, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1394777, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1399493, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1404229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1408987, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1413749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1418491, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1423259, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1428029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1432813, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1437607, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1442411, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1447213, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1452047, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1456867, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1461683, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1466533, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1471397, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1476227, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1481099, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1486003, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1490843, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1495751, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1500643, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1505563, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1510469, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1515377, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1520291, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1525229, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1530173, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1535123, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1540087, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1545059, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1550027, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1555013, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1560007, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1565009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1570043, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1575029, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1580053, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1585093, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1590131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1595173, by norm_num, by norm_num, by norm_num⟩

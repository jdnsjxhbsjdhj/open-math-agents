import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1 at k = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1

private theorem exists_1301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1301*(1301+1) ∧ 1301*(1301+1) < q ∧ q-p < 1301 :=
  ⟨1692629, 1693921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1302*(1302+1) ∧ 1302*(1302+1) < q ∧ q-p < 1302 :=
  ⟨1695233, 1696511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1303*(1303+1) ∧ 1303*(1303+1) < q ∧ q-p < 1303 :=
  ⟨1697827, 1699129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1304*(1304+1) ∧ 1304*(1304+1) < q ∧ q-p < 1304 :=
  ⟨1700431, 1701727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1305*(1305+1) ∧ 1305*(1305+1) < q ∧ q-p < 1305 :=
  ⟨1703041, 1704343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1306*(1306+1) ∧ 1306*(1306+1) < q ∧ q-p < 1306 :=
  ⟨1705667, 1706951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1307*(1307+1) ∧ 1307*(1307+1) < q ∧ q-p < 1307 :=
  ⟨1708307, 1709593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1308*(1308+1) ∧ 1308*(1308+1) < q ∧ q-p < 1308 :=
  ⟨1710869, 1712173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1309*(1309+1) ∧ 1309*(1309+1) < q ∧ q-p < 1309 :=
  ⟨1713493, 1714793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1310*(1310+1) ∧ 1310*(1310+1) < q ∧ q-p < 1310 :=
  ⟨1716139, 1717439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1311*(1311+1) ∧ 1311*(1311+1) < q ∧ q-p < 1311 :=
  ⟨1718747, 1720039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1312*(1312+1) ∧ 1312*(1312+1) < q ∧ q-p < 1312 :=
  ⟨1721371, 1722667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1313*(1313+1) ∧ 1313*(1313+1) < q ∧ q-p < 1313 :=
  ⟨1723991, 1725287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1314*(1314+1) ∧ 1314*(1314+1) < q ∧ q-p < 1314 :=
  ⟨1726601, 1727911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1315*(1315+1) ∧ 1315*(1315+1) < q ∧ q-p < 1315 :=
  ⟨1729237, 1730551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1316*(1316+1) ∧ 1316*(1316+1) < q ∧ q-p < 1316 :=
  ⟨1731871, 1733177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1317*(1317+1) ∧ 1317*(1317+1) < q ∧ q-p < 1317 :=
  ⟨1734497, 1735807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1318*(1318+1) ∧ 1318*(1318+1) < q ∧ q-p < 1318 :=
  ⟨1737161, 1738459, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1319*(1319+1) ∧ 1319*(1319+1) < q ∧ q-p < 1319 :=
  ⟨1739791, 1741099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1320*(1320+1) ∧ 1320*(1320+1) < q ∧ q-p < 1320 :=
  ⟨1742413, 1743727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1321*(1321+1) ∧ 1321*(1321+1) < q ∧ q-p < 1321 :=
  ⟨1745077, 1746383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1322*(1322+1) ∧ 1322*(1322+1) < q ∧ q-p < 1322 :=
  ⟨1747721, 1749023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1323*(1323+1) ∧ 1323*(1323+1) < q ∧ q-p < 1323 :=
  ⟨1750351, 1751653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1324*(1324+1) ∧ 1324*(1324+1) < q ∧ q-p < 1324 :=
  ⟨1752983, 1754303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1325*(1325+1) ∧ 1325*(1325+1) < q ∧ q-p < 1325 :=
  ⟨1755643, 1756957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1326*(1326+1) ∧ 1326*(1326+1) < q ∧ q-p < 1326 :=
  ⟨1758283, 1759607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1327*(1327+1) ∧ 1327*(1327+1) < q ∧ q-p < 1327 :=
  ⟨1760947, 1762259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1328*(1328+1) ∧ 1328*(1328+1) < q ∧ q-p < 1328 :=
  ⟨1763623, 1764949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1329*(1329+1) ∧ 1329*(1329+1) < q ∧ q-p < 1329 :=
  ⟨1766279, 1767593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1330*(1330+1) ∧ 1330*(1330+1) < q ∧ q-p < 1330 :=
  ⟨1768927, 1770233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1331*(1331+1) ∧ 1331*(1331+1) < q ∧ q-p < 1331 :=
  ⟨1771607, 1772893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1332*(1332+1) ∧ 1332*(1332+1) < q ∧ q-p < 1332 :=
  ⟨1774247, 1775563, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1333*(1333+1) ∧ 1333*(1333+1) < q ∧ q-p < 1333 :=
  ⟨1776913, 1778239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1334*(1334+1) ∧ 1334*(1334+1) < q ∧ q-p < 1334 :=
  ⟨1779571, 1780901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1335*(1335+1) ∧ 1335*(1335+1) < q ∧ q-p < 1335 :=
  ⟨1782239, 1783571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1336*(1336+1) ∧ 1336*(1336+1) < q ∧ q-p < 1336 :=
  ⟨1784929, 1786261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1337*(1337+1) ∧ 1337*(1337+1) < q ∧ q-p < 1337 :=
  ⟨1787587, 1788911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1338*(1338+1) ∧ 1338*(1338+1) < q ∧ q-p < 1338 :=
  ⟨1790263, 1791599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1339*(1339+1) ∧ 1339*(1339+1) < q ∧ q-p < 1339 :=
  ⟨1792933, 1794269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1340*(1340+1) ∧ 1340*(1340+1) < q ∧ q-p < 1340 :=
  ⟨1795603, 1796941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1341*(1341+1) ∧ 1341*(1341+1) < q ∧ q-p < 1341 :=
  ⟨1798289, 1799627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1342*(1342+1) ∧ 1342*(1342+1) < q ∧ q-p < 1342 :=
  ⟨1801003, 1802327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1343*(1343+1) ∧ 1343*(1343+1) < q ∧ q-p < 1343 :=
  ⟨1803667, 1804993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1344*(1344+1) ∧ 1344*(1344+1) < q ∧ q-p < 1344 :=
  ⟨1806353, 1807691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1345*(1345+1) ∧ 1345*(1345+1) < q ∧ q-p < 1345 :=
  ⟨1809079, 1810397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1346*(1346+1) ∧ 1346*(1346+1) < q ∧ q-p < 1346 :=
  ⟨1811731, 1813073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1347*(1347+1) ∧ 1347*(1347+1) < q ∧ q-p < 1347 :=
  ⟨1814453, 1815799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1348*(1348+1) ∧ 1348*(1348+1) < q ∧ q-p < 1348 :=
  ⟨1817131, 1818457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1349*(1349+1) ∧ 1349*(1349+1) < q ∧ q-p < 1349 :=
  ⟨1819819, 1821151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1350*(1350+1) ∧ 1350*(1350+1) < q ∧ q-p < 1350 :=
  ⟨1822517, 1823863, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1351*(1351+1) ∧ 1351*(1351+1) < q ∧ q-p < 1351 :=
  ⟨1825207, 1826557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1352*(1352+1) ∧ 1352*(1352+1) < q ∧ q-p < 1352 :=
  ⟨1827929, 1829257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1353*(1353+1) ∧ 1353*(1353+1) < q ∧ q-p < 1353 :=
  ⟨1830617, 1831967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1354*(1354+1) ∧ 1354*(1354+1) < q ∧ q-p < 1354 :=
  ⟨1833383, 1834717, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1355*(1355+1) ∧ 1355*(1355+1) < q ∧ q-p < 1355 :=
  ⟨1836041, 1837387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1356*(1356+1) ∧ 1356*(1356+1) < q ∧ q-p < 1356 :=
  ⟨1838761, 1840109, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1357*(1357+1) ∧ 1357*(1357+1) < q ∧ q-p < 1357 :=
  ⟨1841473, 1842809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1358*(1358+1) ∧ 1358*(1358+1) < q ∧ q-p < 1358 :=
  ⟨1844189, 1845539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1359*(1359+1) ∧ 1359*(1359+1) < q ∧ q-p < 1359 :=
  ⟨1846903, 1848241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1360*(1360+1) ∧ 1360*(1360+1) < q ∧ q-p < 1360 :=
  ⟨1849643, 1850969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1361*(1361+1) ∧ 1361*(1361+1) < q ∧ q-p < 1361 :=
  ⟨1852363, 1853701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1362*(1362+1) ∧ 1362*(1362+1) < q ∧ q-p < 1362 :=
  ⟨1855093, 1856411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1363*(1363+1) ∧ 1363*(1363+1) < q ∧ q-p < 1363 :=
  ⟨1857797, 1859141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1364*(1364+1) ∧ 1364*(1364+1) < q ∧ q-p < 1364 :=
  ⟨1860503, 1861861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1365*(1365+1) ∧ 1365*(1365+1) < q ∧ q-p < 1365 :=
  ⟨1863229, 1864591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1366*(1366+1) ∧ 1366*(1366+1) < q ∧ q-p < 1366 :=
  ⟨1865987, 1867337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1367*(1367+1) ∧ 1367*(1367+1) < q ∧ q-p < 1367 :=
  ⟨1868701, 1870067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1368*(1368+1) ∧ 1368*(1368+1) < q ∧ q-p < 1368 :=
  ⟨1871437, 1872799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1369*(1369+1) ∧ 1369*(1369+1) < q ∧ q-p < 1369 :=
  ⟨1874177, 1875541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1370*(1370+1) ∧ 1370*(1370+1) < q ∧ q-p < 1370 :=
  ⟨1876949, 1878277, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1371*(1371+1) ∧ 1371*(1371+1) < q ∧ q-p < 1371 :=
  ⟨1879663, 1881031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1372*(1372+1) ∧ 1372*(1372+1) < q ∧ q-p < 1372 :=
  ⟨1882403, 1883759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1373*(1373+1) ∧ 1373*(1373+1) < q ∧ q-p < 1373 :=
  ⟨1885151, 1886503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1374*(1374+1) ∧ 1374*(1374+1) < q ∧ q-p < 1374 :=
  ⟨1887917, 1889267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1375*(1375+1) ∧ 1375*(1375+1) < q ∧ q-p < 1375 :=
  ⟨1890643, 1892017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1376*(1376+1) ∧ 1376*(1376+1) < q ∧ q-p < 1376 :=
  ⟨1893391, 1894757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1377*(1377+1) ∧ 1377*(1377+1) < q ∧ q-p < 1377 :=
  ⟨1896149, 1897517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1378*(1378+1) ∧ 1378*(1378+1) < q ∧ q-p < 1378 :=
  ⟨1898893, 1900267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1379*(1379+1) ∧ 1379*(1379+1) < q ∧ q-p < 1379 :=
  ⟨1901699, 1903061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1380*(1380+1) ∧ 1380*(1380+1) < q ∧ q-p < 1380 :=
  ⟨1904407, 1905781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1381*(1381+1) ∧ 1381*(1381+1) < q ∧ q-p < 1381 :=
  ⟨1907203, 1908581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1382*(1382+1) ∧ 1382*(1382+1) < q ∧ q-p < 1382 :=
  ⟨1909949, 1911311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1383*(1383+1) ∧ 1383*(1383+1) < q ∧ q-p < 1383 :=
  ⟨1912727, 1914097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1384*(1384+1) ∧ 1384*(1384+1) < q ∧ q-p < 1384 :=
  ⟨1915477, 1916857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1385*(1385+1) ∧ 1385*(1385+1) < q ∧ q-p < 1385 :=
  ⟨1918283, 1919633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1386*(1386+1) ∧ 1386*(1386+1) < q ∧ q-p < 1386 :=
  ⟨1921013, 1922383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1387*(1387+1) ∧ 1387*(1387+1) < q ∧ q-p < 1387 :=
  ⟨1923787, 1925171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1388*(1388+1) ∧ 1388*(1388+1) < q ∧ q-p < 1388 :=
  ⟨1926571, 1927957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1389*(1389+1) ∧ 1389*(1389+1) < q ∧ q-p < 1389 :=
  ⟨1929349, 1930729, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1390*(1390+1) ∧ 1390*(1390+1) < q ∧ q-p < 1390 :=
  ⟨1932113, 1933499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1391*(1391+1) ∧ 1391*(1391+1) < q ∧ q-p < 1391 :=
  ⟨1934951, 1936289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1392*(1392+1) ∧ 1392*(1392+1) < q ∧ q-p < 1392 :=
  ⟨1937699, 1939057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1393*(1393+1) ∧ 1393*(1393+1) < q ∧ q-p < 1393 :=
  ⟨1940459, 1941851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1394*(1394+1) ∧ 1394*(1394+1) < q ∧ q-p < 1394 :=
  ⟨1943269, 1944659, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1395*(1395+1) ∧ 1395*(1395+1) < q ∧ q-p < 1395 :=
  ⟨1946059, 1947431, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1396*(1396+1) ∧ 1396*(1396+1) < q ∧ q-p < 1396 :=
  ⟨1948847, 1950227, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1397*(1397+1) ∧ 1397*(1397+1) < q ∧ q-p < 1397 :=
  ⟨1951627, 1953013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1398*(1398+1) ∧ 1398*(1398+1) < q ∧ q-p < 1398 :=
  ⟨1954423, 1955809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1399*(1399+1) ∧ 1399*(1399+1) < q ∧ q-p < 1399 :=
  ⟨1957243, 1958603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1400*(1400+1) ∧ 1400*(1400+1) < q ∧ q-p < 1400 :=
  ⟨1960019, 1961411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1401*(1401+1) ∧ 1401*(1401+1) < q ∧ q-p < 1401 :=
  ⟨1962809, 1964203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1402*(1402+1) ∧ 1402*(1402+1) < q ∧ q-p < 1402 :=
  ⟨1965619, 1967011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1403*(1403+1) ∧ 1403*(1403+1) < q ∧ q-p < 1403 :=
  ⟨1968427, 1969819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1404*(1404+1) ∧ 1404*(1404+1) < q ∧ q-p < 1404 :=
  ⟨1971241, 1972627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1405*(1405+1) ∧ 1405*(1405+1) < q ∧ q-p < 1405 :=
  ⟨1974041, 1975439, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1406*(1406+1) ∧ 1406*(1406+1) < q ∧ q-p < 1406 :=
  ⟨1976869, 1978267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1407*(1407+1) ∧ 1407*(1407+1) < q ∧ q-p < 1407 :=
  ⟨1979683, 1981081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1408*(1408+1) ∧ 1408*(1408+1) < q ∧ q-p < 1408 :=
  ⟨1982501, 1983881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1409*(1409+1) ∧ 1409*(1409+1) < q ∧ q-p < 1409 :=
  ⟨1985317, 1986713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1410*(1410+1) ∧ 1410*(1410+1) < q ∧ q-p < 1410 :=
  ⟨1988113, 1989517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1411*(1411+1) ∧ 1411*(1411+1) < q ∧ q-p < 1411 :=
  ⟨1990927, 1992337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1412*(1412+1) ∧ 1412*(1412+1) < q ∧ q-p < 1412 :=
  ⟨1993829, 1995187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1413*(1413+1) ∧ 1413*(1413+1) < q ∧ q-p < 1413 :=
  ⟨1996609, 1997999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1414*(1414+1) ∧ 1414*(1414+1) < q ∧ q-p < 1414 :=
  ⟨1999423, 2000813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1415*(1415+1) ∧ 1415*(1415+1) < q ∧ q-p < 1415 :=
  ⟨2002229, 2003641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1416*(1416+1) ∧ 1416*(1416+1) < q ∧ q-p < 1416 :=
  ⟨2005079, 2006483, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1417*(1417+1) ∧ 1417*(1417+1) < q ∧ q-p < 1417 :=
  ⟨2007899, 2009311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1418*(1418+1) ∧ 1418*(1418+1) < q ∧ q-p < 1418 :=
  ⟨2010733, 2012147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1419*(1419+1) ∧ 1419*(1419+1) < q ∧ q-p < 1419 :=
  ⟨2013589, 2014997, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1420*(1420+1) ∧ 1420*(1420+1) < q ∧ q-p < 1420 :=
  ⟨2016407, 2017823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1421*(1421+1) ∧ 1421*(1421+1) < q ∧ q-p < 1421 :=
  ⟨2019257, 2020663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1422*(1422+1) ∧ 1422*(1422+1) < q ∧ q-p < 1422 :=
  ⟨2022101, 2023507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1423*(1423+1) ∧ 1423*(1423+1) < q ∧ q-p < 1423 :=
  ⟨2024977, 2026361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1424*(1424+1) ∧ 1424*(1424+1) < q ∧ q-p < 1424 :=
  ⟨2027789, 2029207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1425*(1425+1) ∧ 1425*(1425+1) < q ∧ q-p < 1425 :=
  ⟨2030653, 2032057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1426*(1426+1) ∧ 1426*(1426+1) < q ∧ q-p < 1426 :=
  ⟨2033497, 2034913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1427*(1427+1) ∧ 1427*(1427+1) < q ∧ q-p < 1427 :=
  ⟨2036339, 2037757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1428*(1428+1) ∧ 1428*(1428+1) < q ∧ q-p < 1428 :=
  ⟨2039221, 2040641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1429*(1429+1) ∧ 1429*(1429+1) < q ∧ q-p < 1429 :=
  ⟨2042059, 2043479, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1430*(1430+1) ∧ 1430*(1430+1) < q ∧ q-p < 1430 :=
  ⟨2044921, 2046349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1431*(1431+1) ∧ 1431*(1431+1) < q ∧ q-p < 1431 :=
  ⟨2047841, 2049263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1432*(1432+1) ∧ 1432*(1432+1) < q ∧ q-p < 1432 :=
  ⟨2050639, 2052059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1433*(1433+1) ∧ 1433*(1433+1) < q ∧ q-p < 1433 :=
  ⟨2053507, 2054933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1434*(1434+1) ∧ 1434*(1434+1) < q ∧ q-p < 1434 :=
  ⟨2056363, 2057791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1435*(1435+1) ∧ 1435*(1435+1) < q ∧ q-p < 1435 :=
  ⟨2059243, 2060671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1436*(1436+1) ∧ 1436*(1436+1) < q ∧ q-p < 1436 :=
  ⟨2062129, 2063539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1437*(1437+1) ∧ 1437*(1437+1) < q ∧ q-p < 1437 :=
  ⟨2064983, 2066419, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1438*(1438+1) ∧ 1438*(1438+1) < q ∧ q-p < 1438 :=
  ⟨2067911, 2069329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1439*(1439+1) ∧ 1439*(1439+1) < q ∧ q-p < 1439 :=
  ⟨2070749, 2072179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1440*(1440+1) ∧ 1440*(1440+1) < q ∧ q-p < 1440 :=
  ⟨2073607, 2075041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1441*(1441+1) ∧ 1441*(1441+1) < q ∧ q-p < 1441 :=
  ⟨2076539, 2077939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1442*(1442+1) ∧ 1442*(1442+1) < q ∧ q-p < 1442 :=
  ⟨2079401, 2080807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1443*(1443+1) ∧ 1443*(1443+1) < q ∧ q-p < 1443 :=
  ⟨2082253, 2083693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1444*(1444+1) ∧ 1444*(1444+1) < q ∧ q-p < 1444 :=
  ⟨2085151, 2086589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1445*(1445+1) ∧ 1445*(1445+1) < q ∧ q-p < 1445 :=
  ⟨2088061, 2089489, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1446*(1446+1) ∧ 1446*(1446+1) < q ∧ q-p < 1446 :=
  ⟨2090951, 2092369, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1447*(1447+1) ∧ 1447*(1447+1) < q ∧ q-p < 1447 :=
  ⟨2093837, 2095283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1448*(1448+1) ∧ 1448*(1448+1) < q ∧ q-p < 1448 :=
  ⟨2096713, 2098153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1449*(1449+1) ∧ 1449*(1449+1) < q ∧ q-p < 1449 :=
  ⟨2099611, 2101051, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1450*(1450+1) ∧ 1450*(1450+1) < q ∧ q-p < 1450 :=
  ⟨2102519, 2103953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1301_1325 (k : ℕ) (hlo : 1301 ≤ k) (hhi : k ≤ 1325) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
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
private theorem block_1351_1375 (k : ℕ) (hlo : 1351 ≤ k) (hhi : k ≤ 1375) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1376_1400 (k : ℕ) (hlo : 1376 ≤ k) (hhi : k ≤ 1400) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1401_1425 (k : ℕ) (hlo : 1401 ≤ k) (hhi : k ≤ 1425) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1426_1450 (k : ℕ) (hlo : 1426 ≤ k) (hhi : k ≤ 1450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 1301 ≤ k) (hN : k ≤ 1450) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1326 with h1326 | h1326
  · exact block_1301_1325 k hlo (Nat.lt_succ_iff.mp h1326)
  rcases Nat.lt_or_ge k 1351 with h1351 | h1351
  · exact block_1326_1350 k h1326 (Nat.lt_succ_iff.mp h1351)
  rcases Nat.lt_or_ge k 1376 with h1376 | h1376
  · exact block_1351_1375 k h1351 (Nat.lt_succ_iff.mp h1376)
  rcases Nat.lt_or_ge k 1401 with h1401 | h1401
  · exact block_1376_1400 k h1376 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge k 1426 with h1426 | h1426
  · exact block_1401_1425 k h1401 (Nat.lt_succ_iff.mp h1426)
  exact block_1426_1450 k h1426 hN

def H1 : Prop := ∀ k : ℕ, 1300 < k → k ≤ 1450 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1450 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1301 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1450
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1

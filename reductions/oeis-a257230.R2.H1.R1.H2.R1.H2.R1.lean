import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1 at k = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1

private theorem exists_1301 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1301^2 ∧ 1301^2 < q ∧ q-p < 1301 :=
  ⟨1691359, 1692629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1302 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1302^2 ∧ 1302^2 < q ∧ q-p < 1302 :=
  ⟨1693921, 1695209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1303 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1303^2 ∧ 1303^2 < q ∧ q-p < 1303 :=
  ⟨1696543, 1697827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1304 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1304^2 ∧ 1304^2 < q ∧ q-p < 1304 :=
  ⟨1699129, 1700423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1305^2 ∧ 1305^2 < q ∧ q-p < 1305 :=
  ⟨1701743, 1703041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1306 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1306^2 ∧ 1306^2 < q ∧ q-p < 1306 :=
  ⟨1704343, 1705637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1307^2 ∧ 1307^2 < q ∧ q-p < 1307 :=
  ⟨1706977, 1708283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1308 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1308^2 ∧ 1308^2 < q ∧ q-p < 1308 :=
  ⟨1709593, 1710869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1309^2 ∧ 1309^2 < q ∧ q-p < 1309 :=
  ⟨1712197, 1713493, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1310 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1310^2 ∧ 1310^2 < q ∧ q-p < 1310 :=
  ⟨1714813, 1716103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1311^2 ∧ 1311^2 < q ∧ q-p < 1311 :=
  ⟨1717439, 1718723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1312 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1312^2 ∧ 1312^2 < q ∧ q-p < 1312 :=
  ⟨1720039, 1721347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1313^2 ∧ 1313^2 < q ∧ q-p < 1313 :=
  ⟨1722667, 1723973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1314 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1314^2 ∧ 1314^2 < q ∧ q-p < 1314 :=
  ⟨1725287, 1726597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1315^2 ∧ 1315^2 < q ∧ q-p < 1315 :=
  ⟨1727923, 1729229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1316 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1316^2 ∧ 1316^2 < q ∧ q-p < 1316 :=
  ⟨1730551, 1731857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1317^2 ∧ 1317^2 < q ∧ q-p < 1317 :=
  ⟨1733183, 1734497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1318 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1318^2 ∧ 1318^2 < q ∧ q-p < 1318 :=
  ⟨1735847, 1737161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1319^2 ∧ 1319^2 < q ∧ q-p < 1319 :=
  ⟨1738459, 1739767, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1320 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1320^2 ∧ 1320^2 < q ∧ q-p < 1320 :=
  ⟨1741099, 1742401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1321^2 ∧ 1321^2 < q ∧ q-p < 1321 :=
  ⟨1743737, 1745057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1322 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1322^2 ∧ 1322^2 < q ∧ q-p < 1322 :=
  ⟨1746383, 1747699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1323^2 ∧ 1323^2 < q ∧ q-p < 1323 :=
  ⟨1749029, 1750351, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1324 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1324^2 ∧ 1324^2 < q ∧ q-p < 1324 :=
  ⟨1751671, 1752977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1325 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1325^2 ∧ 1325^2 < q ∧ q-p < 1325 :=
  ⟨1754309, 1755629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1326 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1326^2 ∧ 1326^2 < q ∧ q-p < 1326 :=
  ⟨1756969, 1758283, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1327 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1327^2 ∧ 1327^2 < q ∧ q-p < 1327 :=
  ⟨1759627, 1760947, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1328 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1328^2 ∧ 1328^2 < q ∧ q-p < 1328 :=
  ⟨1762279, 1763603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1329 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1329^2 ∧ 1329^2 < q ∧ q-p < 1329 :=
  ⟨1764949, 1766243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1330 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1330^2 ∧ 1330^2 < q ∧ q-p < 1330 :=
  ⟨1767593, 1768903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1331 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1331^2 ∧ 1331^2 < q ∧ q-p < 1331 :=
  ⟨1770277, 1771607, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1332 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1332^2 ∧ 1332^2 < q ∧ q-p < 1332 :=
  ⟨1772923, 1774247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1333 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1333^2 ∧ 1333^2 < q ∧ q-p < 1333 :=
  ⟨1775591, 1776913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1334 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1334^2 ∧ 1334^2 < q ∧ q-p < 1334 :=
  ⟨1778239, 1779571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1335 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1335^2 ∧ 1335^2 < q ∧ q-p < 1335 :=
  ⟨1780939, 1782239, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1336 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1336^2 ∧ 1336^2 < q ∧ q-p < 1336 :=
  ⟨1783571, 1784903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1337 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1337^2 ∧ 1337^2 < q ∧ q-p < 1337 :=
  ⟨1786261, 1787573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1338 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1338^2 ∧ 1338^2 < q ∧ q-p < 1338 :=
  ⟨1788931, 1790263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1339 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1339^2 ∧ 1339^2 < q ∧ q-p < 1339 :=
  ⟨1791599, 1792927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1340 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1340^2 ∧ 1340^2 < q ∧ q-p < 1340 :=
  ⟨1794269, 1795601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1341 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1341^2 ∧ 1341^2 < q ∧ q-p < 1341 :=
  ⟨1796953, 1798289, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1342 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1342^2 ∧ 1342^2 < q ∧ q-p < 1342 :=
  ⟨1799639, 1800973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1343 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1343^2 ∧ 1343^2 < q ∧ q-p < 1343 :=
  ⟨1802327, 1803667, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1344 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1344^2 ∧ 1344^2 < q ∧ q-p < 1344 :=
  ⟨1805003, 1806341, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1345 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1345^2 ∧ 1345^2 < q ∧ q-p < 1345 :=
  ⟨1807691, 1809029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1346 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1346^2 ∧ 1346^2 < q ∧ q-p < 1346 :=
  ⟨1810397, 1811723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1347 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1347^2 ∧ 1347^2 < q ∧ q-p < 1347 :=
  ⟨1813073, 1814413, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1348 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1348^2 ∧ 1348^2 < q ∧ q-p < 1348 :=
  ⟨1815799, 1817131, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1349 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1349^2 ∧ 1349^2 < q ∧ q-p < 1349 :=
  ⟨1818499, 1819819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1350 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1350^2 ∧ 1350^2 < q ∧ q-p < 1350 :=
  ⟨1821167, 1822501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1351 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1351^2 ∧ 1351^2 < q ∧ q-p < 1351 :=
  ⟨1823863, 1825207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1352 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1352^2 ∧ 1352^2 < q ∧ q-p < 1352 :=
  ⟨1826609, 1827929, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1353 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1353^2 ∧ 1353^2 < q ∧ q-p < 1353 :=
  ⟨1829281, 1830613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1354 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1354^2 ∧ 1354^2 < q ∧ q-p < 1354 :=
  ⟨1831967, 1833317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1355 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1355^2 ∧ 1355^2 < q ∧ q-p < 1355 :=
  ⟨1834717, 1836031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1356 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1356^2 ∧ 1356^2 < q ∧ q-p < 1356 :=
  ⟨1837387, 1838741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1357 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1357^2 ∧ 1357^2 < q ∧ q-p < 1357 :=
  ⟨1840117, 1841473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1358 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1358^2 ∧ 1358^2 < q ∧ q-p < 1358 :=
  ⟨1842839, 1844179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1359 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1359^2 ∧ 1359^2 < q ∧ q-p < 1359 :=
  ⟨1845551, 1846903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1360 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1360^2 ∧ 1360^2 < q ∧ q-p < 1360 :=
  ⟨1848277, 1849609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1361 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1361^2 ∧ 1361^2 < q ∧ q-p < 1361 :=
  ⟨1850969, 1852327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1362 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1362^2 ∧ 1362^2 < q ∧ q-p < 1362 :=
  ⟨1853743, 1855093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1363 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1363^2 ∧ 1363^2 < q ∧ q-p < 1363 :=
  ⟨1856411, 1857773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1364 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1364^2 ∧ 1364^2 < q ∧ q-p < 1364 :=
  ⟨1859141, 1860503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1365 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1365^2 ∧ 1365^2 < q ∧ q-p < 1365 :=
  ⟨1861879, 1863229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1366 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1366^2 ∧ 1366^2 < q ∧ q-p < 1366 :=
  ⟨1864601, 1865957, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1367 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1367^2 ∧ 1367^2 < q ∧ q-p < 1367 :=
  ⟨1867337, 1868693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1368 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1368^2 ∧ 1368^2 < q ∧ q-p < 1368 :=
  ⟨1870079, 1871437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1369 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1369^2 ∧ 1369^2 < q ∧ q-p < 1369 :=
  ⟨1872817, 1874177, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1370 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1370^2 ∧ 1370^2 < q ∧ q-p < 1370 :=
  ⟨1875583, 1876949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1371 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1371^2 ∧ 1371^2 < q ∧ q-p < 1371 :=
  ⟨1878277, 1879643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1372 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1372^2 ∧ 1372^2 < q ∧ q-p < 1372 :=
  ⟨1881037, 1882403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1373 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1373^2 ∧ 1373^2 < q ∧ q-p < 1373 :=
  ⟨1883857, 1885151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1374 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1374^2 ∧ 1374^2 < q ∧ q-p < 1374 :=
  ⟨1886509, 1887877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1375 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1375^2 ∧ 1375^2 < q ∧ q-p < 1375 :=
  ⟨1889267, 1890631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1376 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1376^2 ∧ 1376^2 < q ∧ q-p < 1376 :=
  ⟨1892017, 1893377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1377 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1377^2 ∧ 1377^2 < q ∧ q-p < 1377 :=
  ⟨1894757, 1896133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1378 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1378^2 ∧ 1378^2 < q ∧ q-p < 1378 :=
  ⟨1897517, 1898887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1379 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1379^2 ∧ 1379^2 < q ∧ q-p < 1379 :=
  ⟨1900273, 1901651, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1380 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1380^2 ∧ 1380^2 < q ∧ q-p < 1380 :=
  ⟨1903061, 1904407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1381 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1381^2 ∧ 1381^2 < q ∧ q-p < 1381 :=
  ⟨1905821, 1907189, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1382 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1382^2 ∧ 1382^2 < q ∧ q-p < 1382 :=
  ⟨1908581, 1909927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1383 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1383^2 ∧ 1383^2 < q ∧ q-p < 1383 :=
  ⟨1911311, 1912693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1384 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1384^2 ∧ 1384^2 < q ∧ q-p < 1384 :=
  ⟨1914097, 1915469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1385 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1385^2 ∧ 1385^2 < q ∧ q-p < 1385 :=
  ⟨1916857, 1918237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1386^2 ∧ 1386^2 < q ∧ q-p < 1386 :=
  ⟨1919633, 1921013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1387^2 ∧ 1387^2 < q ∧ q-p < 1387 :=
  ⟨1922407, 1923781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1388^2 ∧ 1388^2 < q ∧ q-p < 1388 :=
  ⟨1925191, 1926569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1389^2 ∧ 1389^2 < q ∧ q-p < 1389 :=
  ⟨1927957, 1929329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1390^2 ∧ 1390^2 < q ∧ q-p < 1390 :=
  ⟨1930729, 1932107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1391^2 ∧ 1391^2 < q ∧ q-p < 1391 :=
  ⟨1933499, 1934887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1392^2 ∧ 1392^2 < q ∧ q-p < 1392 :=
  ⟨1936327, 1937699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1393^2 ∧ 1393^2 < q ∧ q-p < 1393 :=
  ⟨1939073, 1940453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1394^2 ∧ 1394^2 < q ∧ q-p < 1394 :=
  ⟨1941851, 1943237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1395 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1395^2 ∧ 1395^2 < q ∧ q-p < 1395 :=
  ⟨1944659, 1946029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1396 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1396^2 ∧ 1396^2 < q ∧ q-p < 1396 :=
  ⟨1947457, 1948847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1397^2 ∧ 1397^2 < q ∧ q-p < 1397 :=
  ⟨1950253, 1951627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1398^2 ∧ 1398^2 < q ∧ q-p < 1398 :=
  ⟨1953041, 1954411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1399 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1399^2 ∧ 1399^2 < q ∧ q-p < 1399 :=
  ⟨1955873, 1957243, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1400^2 ∧ 1400^2 < q ∧ q-p < 1400 :=
  ⟨1958617, 1960009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1401^2 ∧ 1401^2 < q ∧ q-p < 1401 :=
  ⟨1961411, 1962809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1402^2 ∧ 1402^2 < q ∧ q-p < 1402 :=
  ⟨1964243, 1965619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1403^2 ∧ 1403^2 < q ∧ q-p < 1403 :=
  ⟨1967027, 1968427, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1404^2 ∧ 1404^2 < q ∧ q-p < 1404 :=
  ⟨1969889, 1971241, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1405^2 ∧ 1405^2 < q ∧ q-p < 1405 :=
  ⟨1972627, 1974029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1406^2 ∧ 1406^2 < q ∧ q-p < 1406 :=
  ⟨1975439, 1976837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1407^2 ∧ 1407^2 < q ∧ q-p < 1407 :=
  ⟨1978289, 1979683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1408^2 ∧ 1408^2 < q ∧ q-p < 1408 :=
  ⟨1981081, 1982467, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1409^2 ∧ 1409^2 < q ∧ q-p < 1409 :=
  ⟨1983881, 1985287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1410^2 ∧ 1410^2 < q ∧ q-p < 1410 :=
  ⟨1986713, 1988101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1411^2 ∧ 1411^2 < q ∧ q-p < 1411 :=
  ⟨1989517, 1990927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1412^2 ∧ 1412^2 < q ∧ q-p < 1412 :=
  ⟨1992373, 1993757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1413^2 ∧ 1413^2 < q ∧ q-p < 1413 :=
  ⟨1995187, 1996573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1414^2 ∧ 1414^2 < q ∧ q-p < 1414 :=
  ⟨1998019, 1999423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1415^2 ∧ 1415^2 < q ∧ q-p < 1415 :=
  ⟨2000863, 2002229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1416^2 ∧ 1416^2 < q ∧ q-p < 1416 :=
  ⟨2003647, 2005057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1417^2 ∧ 1417^2 < q ∧ q-p < 1417 :=
  ⟨2006483, 2007899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1418^2 ∧ 1418^2 < q ∧ q-p < 1418 :=
  ⟨2009311, 2010727, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1419^2 ∧ 1419^2 < q ∧ q-p < 1419 :=
  ⟨2012173, 2013589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1420^2 ∧ 1420^2 < q ∧ q-p < 1420 :=
  ⟨2014997, 2016401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1421^2 ∧ 1421^2 < q ∧ q-p < 1421 :=
  ⟨2017837, 2019257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1422^2 ∧ 1422^2 < q ∧ q-p < 1422 :=
  ⟨2020687, 2022101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1423^2 ∧ 1423^2 < q ∧ q-p < 1423 :=
  ⟨2023529, 2024933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1424^2 ∧ 1424^2 < q ∧ q-p < 1424 :=
  ⟨2026361, 2027783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1425^2 ∧ 1425^2 < q ∧ q-p < 1425 :=
  ⟨2029207, 2030627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1426^2 ∧ 1426^2 < q ∧ q-p < 1426 :=
  ⟨2032103, 2033497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1427^2 ∧ 1427^2 < q ∧ q-p < 1427 :=
  ⟨2034913, 2036339, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1428^2 ∧ 1428^2 < q ∧ q-p < 1428 :=
  ⟨2037787, 2039197, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1429^2 ∧ 1429^2 < q ∧ q-p < 1429 :=
  ⟨2040641, 2042059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1430^2 ∧ 1430^2 < q ∧ q-p < 1430 :=
  ⟨2043479, 2044901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1431^2 ∧ 1431^2 < q ∧ q-p < 1431 :=
  ⟨2046353, 2047781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1432^2 ∧ 1432^2 < q ∧ q-p < 1432 :=
  ⟨2049263, 2050639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1433^2 ∧ 1433^2 < q ∧ q-p < 1433 :=
  ⟨2052097, 2053507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1434^2 ∧ 1434^2 < q ∧ q-p < 1434 :=
  ⟨2054933, 2056357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1435^2 ∧ 1435^2 < q ∧ q-p < 1435 :=
  ⟨2057807, 2059231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1436^2 ∧ 1436^2 < q ∧ q-p < 1436 :=
  ⟨2060749, 2062129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1437^2 ∧ 1437^2 < q ∧ q-p < 1437 :=
  ⟨2063539, 2064971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1438^2 ∧ 1438^2 < q ∧ q-p < 1438 :=
  ⟨2066419, 2067851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1439^2 ∧ 1439^2 < q ∧ q-p < 1439 :=
  ⟨2069329, 2070737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1440^2 ∧ 1440^2 < q ∧ q-p < 1440 :=
  ⟨2072179, 2073601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1441^2 ∧ 1441^2 < q ∧ q-p < 1441 :=
  ⟨2075111, 2076539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1442^2 ∧ 1442^2 < q ∧ q-p < 1442 :=
  ⟨2077969, 2079401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1443^2 ∧ 1443^2 < q ∧ q-p < 1443 :=
  ⟨2080847, 2082253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1444^2 ∧ 1444^2 < q ∧ q-p < 1444 :=
  ⟨2083709, 2085143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1445^2 ∧ 1445^2 < q ∧ q-p < 1445 :=
  ⟨2086621, 2088061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1446^2 ∧ 1446^2 < q ∧ q-p < 1446 :=
  ⟨2089489, 2090923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1447^2 ∧ 1447^2 < q ∧ q-p < 1447 :=
  ⟨2092369, 2093813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1448^2 ∧ 1448^2 < q ∧ q-p < 1448 :=
  ⟨2095283, 2096713, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1449^2 ∧ 1449^2 < q ∧ q-p < 1449 :=
  ⟨2098169, 2099611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1450^2 ∧ 1450^2 < q ∧ q-p < 1450 :=
  ⟨2101091, 2102519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1301_1325 (k : ℕ) (hlo : 1301 ≤ k) (hhi : k ≤ 1325) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 1300 < k → k ≤ 1450 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1450 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1301 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1450
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1

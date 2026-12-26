import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1 at k = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1451*(1451+1) ∧ 1451*(1451+1) < q ∧ q-p < 1451 :=
  ⟨2105407, 2106857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1452*(1452+1) ∧ 1452*(1452+1) < q ∧ q-p < 1452 :=
  ⟨2108317, 2109761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1453*(1453+1) ∧ 1453*(1453+1) < q ∧ q-p < 1453 :=
  ⟨2111231, 2112683, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1454*(1454+1) ∧ 1454*(1454+1) < q ∧ q-p < 1454 :=
  ⟨2114141, 2115571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1455*(1455+1) ∧ 1455*(1455+1) < q ∧ q-p < 1455 :=
  ⟨2117039, 2118491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1456*(1456+1) ∧ 1456*(1456+1) < q ∧ q-p < 1456 :=
  ⟨2119967, 2121403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1457*(1457+1) ∧ 1457*(1457+1) < q ∧ q-p < 1457 :=
  ⟨2122873, 2124319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1458*(1458+1) ∧ 1458*(1458+1) < q ∧ q-p < 1458 :=
  ⟨2125813, 2127269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1459*(1459+1) ∧ 1459*(1459+1) < q ∧ q-p < 1459 :=
  ⟨2128727, 2130169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1460*(1460+1) ∧ 1460*(1460+1) < q ∧ q-p < 1460 :=
  ⟨2131651, 2133097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1461*(1461+1) ∧ 1461*(1461+1) < q ∧ q-p < 1461 :=
  ⟨2134579, 2136011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1462*(1462+1) ∧ 1462*(1462+1) < q ∧ q-p < 1462 :=
  ⟨2137451, 2138909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1463*(1463+1) ∧ 1463*(1463+1) < q ∧ q-p < 1463 :=
  ⟨2140387, 2141849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1464*(1464+1) ∧ 1464*(1464+1) < q ∧ q-p < 1464 :=
  ⟨2143331, 2144783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1465*(1465+1) ∧ 1465*(1465+1) < q ∧ q-p < 1465 :=
  ⟨2146231, 2147693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1466*(1466+1) ∧ 1466*(1466+1) < q ∧ q-p < 1466 :=
  ⟨2149177, 2150639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1467*(1467+1) ∧ 1467*(1467+1) < q ∧ q-p < 1467 :=
  ⟨2152103, 2153561, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1468*(1468+1) ∧ 1468*(1468+1) < q ∧ q-p < 1468 :=
  ⟨2155057, 2156507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1469*(1469+1) ∧ 1469*(1469+1) < q ∧ q-p < 1469 :=
  ⟨2157989, 2159449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1470*(1470+1) ∧ 1470*(1470+1) < q ∧ q-p < 1470 :=
  ⟨2160923, 2162387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1471*(1471+1) ∧ 1471*(1471+1) < q ∧ q-p < 1471 :=
  ⟨2163851, 2165321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1472*(1472+1) ∧ 1472*(1472+1) < q ∧ q-p < 1472 :=
  ⟨2166797, 2168263, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1473*(1473+1) ∧ 1473*(1473+1) < q ∧ q-p < 1473 :=
  ⟨2169749, 2171203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1474*(1474+1) ∧ 1474*(1474+1) < q ∧ q-p < 1474 :=
  ⟨2172701, 2174171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1475*(1475+1) ∧ 1475*(1475+1) < q ∧ q-p < 1475 :=
  ⟨2175629, 2177101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1476*(1476+1) ∧ 1476*(1476+1) < q ∧ q-p < 1476 :=
  ⟨2178599, 2180071, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1477*(1477+1) ∧ 1477*(1477+1) < q ∧ q-p < 1477 :=
  ⟨2181577, 2183029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1478*(1478+1) ∧ 1478*(1478+1) < q ∧ q-p < 1478 :=
  ⟨2184499, 2185973, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1479*(1479+1) ∧ 1479*(1479+1) < q ∧ q-p < 1479 :=
  ⟨2187511, 2188981, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1480*(1480+1) ∧ 1480*(1480+1) < q ∧ q-p < 1480 :=
  ⟨2190407, 2191883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1481*(1481+1) ∧ 1481*(1481+1) < q ∧ q-p < 1481 :=
  ⟨2193371, 2194847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1482*(1482+1) ∧ 1482*(1482+1) < q ∧ q-p < 1482 :=
  ⟨2196367, 2197847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1483*(1483+1) ∧ 1483*(1483+1) < q ∧ q-p < 1483 :=
  ⟨2199299, 2200777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1484*(1484+1) ∧ 1484*(1484+1) < q ∧ q-p < 1484 :=
  ⟨2202269, 2203741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1485*(1485+1) ∧ 1485*(1485+1) < q ∧ q-p < 1485 :=
  ⟨2205239, 2206723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1486*(1486+1) ∧ 1486*(1486+1) < q ∧ q-p < 1486 :=
  ⟨2208203, 2209687, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1487*(1487+1) ∧ 1487*(1487+1) < q ∧ q-p < 1487 :=
  ⟨2211179, 2212657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1488*(1488+1) ∧ 1488*(1488+1) < q ∧ q-p < 1488 :=
  ⟨2214161, 2215639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1489*(1489+1) ∧ 1489*(1489+1) < q ∧ q-p < 1489 :=
  ⟨2217143, 2218613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1490*(1490+1) ∧ 1490*(1490+1) < q ∧ q-p < 1490 :=
  ⟨2220151, 2221631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1491*(1491+1) ∧ 1491*(1491+1) < q ∧ q-p < 1491 :=
  ⟨2223113, 2224597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1492*(1492+1) ∧ 1492*(1492+1) < q ∧ q-p < 1492 :=
  ⟨2226131, 2227583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1493*(1493+1) ∧ 1493*(1493+1) < q ∧ q-p < 1493 :=
  ⟨2229083, 2230549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1494*(1494+1) ∧ 1494*(1494+1) < q ∧ q-p < 1494 :=
  ⟨2232053, 2233531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1495*(1495+1) ∧ 1495*(1495+1) < q ∧ q-p < 1495 :=
  ⟨2235083, 2236573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1496*(1496+1) ∧ 1496*(1496+1) < q ∧ q-p < 1496 :=
  ⟨2238043, 2239519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1497*(1497+1) ∧ 1497*(1497+1) < q ∧ q-p < 1497 :=
  ⟨2241037, 2242517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1498*(1498+1) ∧ 1498*(1498+1) < q ∧ q-p < 1498 :=
  ⟨2244091, 2245541, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1499*(1499+1) ∧ 1499*(1499+1) < q ∧ q-p < 1499 :=
  ⟨2247019, 2248507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1500*(1500+1) ∧ 1500*(1500+1) < q ∧ q-p < 1500 :=
  ⟨2250013, 2251507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1501*(1501+1) ∧ 1501*(1501+1) < q ∧ q-p < 1501 :=
  ⟨2253023, 2254507, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1502*(1502+1) ∧ 1502*(1502+1) < q ∧ q-p < 1502 :=
  ⟨2256013, 2257511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1503*(1503+1) ∧ 1503*(1503+1) < q ∧ q-p < 1503 :=
  ⟨2259029, 2260519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1504*(1504+1) ∧ 1504*(1504+1) < q ∧ q-p < 1504 :=
  ⟨2262031, 2263531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1505*(1505+1) ∧ 1505*(1505+1) < q ∧ q-p < 1505 :=
  ⟨2265049, 2266531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1506*(1506+1) ∧ 1506*(1506+1) < q ∧ q-p < 1506 :=
  ⟨2268103, 2269601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1507*(1507+1) ∧ 1507*(1507+1) < q ∧ q-p < 1507 :=
  ⟨2271053, 2272559, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1508*(1508+1) ∧ 1508*(1508+1) < q ∧ q-p < 1508 :=
  ⟨2274089, 2275583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1509*(1509+1) ∧ 1509*(1509+1) < q ∧ q-p < 1509 :=
  ⟨2277127, 2278631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1510*(1510+1) ∧ 1510*(1510+1) < q ∧ q-p < 1510 :=
  ⟨2280127, 2281619, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1511*(1511+1) ∧ 1511*(1511+1) < q ∧ q-p < 1511 :=
  ⟨2283137, 2284637, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1512*(1512+1) ∧ 1512*(1512+1) < q ∧ q-p < 1512 :=
  ⟨2286169, 2287661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1513*(1513+1) ∧ 1513*(1513+1) < q ∧ q-p < 1513 :=
  ⟨2289193, 2290703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1514*(1514+1) ∧ 1514*(1514+1) < q ∧ q-p < 1514 :=
  ⟨2292221, 2293723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1515*(1515+1) ∧ 1515*(1515+1) < q ∧ q-p < 1515 :=
  ⟨2295233, 2296741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1516*(1516+1) ∧ 1516*(1516+1) < q ∧ q-p < 1516 :=
  ⟨2298293, 2299783, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1517*(1517+1) ∧ 1517*(1517+1) < q ∧ q-p < 1517 :=
  ⟨2301361, 2302841, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1518*(1518+1) ∧ 1518*(1518+1) < q ∧ q-p < 1518 :=
  ⟨2304373, 2305883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1519*(1519+1) ∧ 1519*(1519+1) < q ∧ q-p < 1519 :=
  ⟨2307367, 2308883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1520*(1520+1) ∧ 1520*(1520+1) < q ∧ q-p < 1520 :=
  ⟨2310421, 2311921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1521*(1521+1) ∧ 1521*(1521+1) < q ∧ q-p < 1521 :=
  ⟨2313461, 2314969, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1522*(1522+1) ∧ 1522*(1522+1) < q ∧ q-p < 1522 :=
  ⟨2316511, 2318021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1523*(1523+1) ∧ 1523*(1523+1) < q ∧ q-p < 1523 :=
  ⟨2319553, 2321057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1524*(1524+1) ∧ 1524*(1524+1) < q ∧ q-p < 1524 :=
  ⟨2322629, 2324117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1525*(1525+1) ∧ 1525*(1525+1) < q ∧ q-p < 1525 :=
  ⟨2325629, 2327153, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1526*(1526+1) ∧ 1526*(1526+1) < q ∧ q-p < 1526 :=
  ⟨2328691, 2330203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1527*(1527+1) ∧ 1527*(1527+1) < q ∧ q-p < 1527 :=
  ⟨2331767, 2333293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1528*(1528+1) ∧ 1528*(1528+1) < q ∧ q-p < 1528 :=
  ⟨2334823, 2336333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1529*(1529+1) ∧ 1529*(1529+1) < q ∧ q-p < 1529 :=
  ⟨2337851, 2339371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1530*(1530+1) ∧ 1530*(1530+1) < q ∧ q-p < 1530 :=
  ⟨2340911, 2342437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1531*(1531+1) ∧ 1531*(1531+1) < q ∧ q-p < 1531 :=
  ⟨2343989, 2345501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1532*(1532+1) ∧ 1532*(1532+1) < q ∧ q-p < 1532 :=
  ⟨2347043, 2348569, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1533*(1533+1) ∧ 1533*(1533+1) < q ∧ q-p < 1533 :=
  ⟨2350111, 2351641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1534*(1534+1) ∧ 1534*(1534+1) < q ∧ q-p < 1534 :=
  ⟨2353177, 2354701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1535*(1535+1) ∧ 1535*(1535+1) < q ∧ q-p < 1535 :=
  ⟨2356259, 2357791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1536*(1536+1) ∧ 1536*(1536+1) < q ∧ q-p < 1536 :=
  ⟨2359303, 2360833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1537*(1537+1) ∧ 1537*(1537+1) < q ∧ q-p < 1537 :=
  ⟨2362411, 2363909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1538*(1538+1) ∧ 1538*(1538+1) < q ∧ q-p < 1538 :=
  ⟨2365457, 2366989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1539*(1539+1) ∧ 1539*(1539+1) < q ∧ q-p < 1539 :=
  ⟨2368523, 2370061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1540*(1540+1) ∧ 1540*(1540+1) < q ∧ q-p < 1540 :=
  ⟨2371631, 2373167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1541*(1541+1) ∧ 1541*(1541+1) < q ∧ q-p < 1541 :=
  ⟨2374699, 2376229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1542*(1542+1) ∧ 1542*(1542+1) < q ∧ q-p < 1542 :=
  ⟨2377787, 2379317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1543*(1543+1) ∧ 1543*(1543+1) < q ∧ q-p < 1543 :=
  ⟨2380877, 2382407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1544*(1544+1) ∧ 1544*(1544+1) < q ∧ q-p < 1544 :=
  ⟨2383991, 2385499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1545*(1545+1) ∧ 1545*(1545+1) < q ∧ q-p < 1545 :=
  ⟨2387039, 2388583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1546*(1546+1) ∧ 1546*(1546+1) < q ∧ q-p < 1546 :=
  ⟨2390147, 2391671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1547*(1547+1) ∧ 1547*(1547+1) < q ∧ q-p < 1547 :=
  ⟨2393233, 2394757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1548*(1548+1) ∧ 1548*(1548+1) < q ∧ q-p < 1548 :=
  ⟨2396309, 2397853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1549*(1549+1) ∧ 1549*(1549+1) < q ∧ q-p < 1549 :=
  ⟨2399461, 2400971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1550*(1550+1) ∧ 1550*(1550+1) < q ∧ q-p < 1550 :=
  ⟨2402537, 2404067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1551*(1551+1) ∧ 1551*(1551+1) < q ∧ q-p < 1551 :=
  ⟨2405621, 2407159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1552*(1552+1) ∧ 1552*(1552+1) < q ∧ q-p < 1552 :=
  ⟨2408723, 2410271, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1553*(1553+1) ∧ 1553*(1553+1) < q ∧ q-p < 1553 :=
  ⟨2411821, 2413373, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1554*(1554+1) ∧ 1554*(1554+1) < q ∧ q-p < 1554 :=
  ⟨2414947, 2416487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1555*(1555+1) ∧ 1555*(1555+1) < q ∧ q-p < 1555 :=
  ⟨2418037, 2419583, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1556*(1556+1) ∧ 1556*(1556+1) < q ∧ q-p < 1556 :=
  ⟨2421149, 2422697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1557*(1557+1) ∧ 1557*(1557+1) < q ∧ q-p < 1557 :=
  ⟨2424283, 2425837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1558*(1558+1) ∧ 1558*(1558+1) < q ∧ q-p < 1558 :=
  ⟨2427389, 2428931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1559*(1559+1) ∧ 1559*(1559+1) < q ∧ q-p < 1559 :=
  ⟨2430487, 2432041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1560*(1560+1) ∧ 1560*(1560+1) < q ∧ q-p < 1560 :=
  ⟨2433631, 2435161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1561*(1561+1) ∧ 1561*(1561+1) < q ∧ q-p < 1561 :=
  ⟨2436757, 2438309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1562*(1562+1) ∧ 1562*(1562+1) < q ∧ q-p < 1562 :=
  ⟨2439881, 2441407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1563*(1563+1) ∧ 1563*(1563+1) < q ∧ q-p < 1563 :=
  ⟨2442977, 2444537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1564*(1564+1) ∧ 1564*(1564+1) < q ∧ q-p < 1564 :=
  ⟨2446139, 2447681, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1565*(1565+1) ∧ 1565*(1565+1) < q ∧ q-p < 1565 :=
  ⟨2449259, 2450807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1566*(1566+1) ∧ 1566*(1566+1) < q ∧ q-p < 1566 :=
  ⟨2452367, 2453923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1567*(1567+1) ∧ 1567*(1567+1) < q ∧ q-p < 1567 :=
  ⟨2455507, 2457073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1568*(1568+1) ∧ 1568*(1568+1) < q ∧ q-p < 1568 :=
  ⟨2458633, 2460193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1569*(1569+1) ∧ 1569*(1569+1) < q ∧ q-p < 1569 :=
  ⟨2461801, 2463359, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1570*(1570+1) ∧ 1570*(1570+1) < q ∧ q-p < 1570 :=
  ⟨2464909, 2466473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1571*(1571+1) ∧ 1571*(1571+1) < q ∧ q-p < 1571 :=
  ⟨2468069, 2469629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1572*(1572+1) ∧ 1572*(1572+1) < q ∧ q-p < 1572 :=
  ⟨2471219, 2472781, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1573*(1573+1) ∧ 1573*(1573+1) < q ∧ q-p < 1573 :=
  ⟨2474383, 2475911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1574*(1574+1) ∧ 1574*(1574+1) < q ∧ q-p < 1574 :=
  ⟨2477521, 2479069, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1575*(1575+1) ∧ 1575*(1575+1) < q ∧ q-p < 1575 :=
  ⟨2480663, 2482237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1576*(1576+1) ∧ 1576*(1576+1) < q ∧ q-p < 1576 :=
  ⟨2483797, 2485367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1577*(1577+1) ∧ 1577*(1577+1) < q ∧ q-p < 1577 :=
  ⟨2486963, 2488537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1578*(1578+1) ∧ 1578*(1578+1) < q ∧ q-p < 1578 :=
  ⟨2490101, 2491669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1579*(1579+1) ∧ 1579*(1579+1) < q ∧ q-p < 1579 :=
  ⟨2493259, 2494823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1580*(1580+1) ∧ 1580*(1580+1) < q ∧ q-p < 1580 :=
  ⟨2496413, 2497991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1581*(1581+1) ∧ 1581*(1581+1) < q ∧ q-p < 1581 :=
  ⟨2499577, 2501143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1582*(1582+1) ∧ 1582*(1582+1) < q ∧ q-p < 1582 :=
  ⟨2502761, 2504317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1583*(1583+1) ∧ 1583*(1583+1) < q ∧ q-p < 1583 :=
  ⟨2505901, 2507473, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1584*(1584+1) ∧ 1584*(1584+1) < q ∧ q-p < 1584 :=
  ⟨2509079, 2510653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1585*(1585+1) ∧ 1585*(1585+1) < q ∧ q-p < 1585 :=
  ⟨2512249, 2513827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1586*(1586+1) ∧ 1586*(1586+1) < q ∧ q-p < 1586 :=
  ⟨2515411, 2516993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1587*(1587+1) ∧ 1587*(1587+1) < q ∧ q-p < 1587 :=
  ⟨2518591, 2520169, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1588*(1588+1) ∧ 1588*(1588+1) < q ∧ q-p < 1588 :=
  ⟨2521751, 2523337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1589*(1589+1) ∧ 1589*(1589+1) < q ∧ q-p < 1589 :=
  ⟨2524937, 2526521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1590*(1590+1) ∧ 1590*(1590+1) < q ∧ q-p < 1590 :=
  ⟨2528129, 2529691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1591*(1591+1) ∧ 1591*(1591+1) < q ∧ q-p < 1591 :=
  ⟨2531293, 2532883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1592*(1592+1) ∧ 1592*(1592+1) < q ∧ q-p < 1592 :=
  ⟨2534471, 2536057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1593*(1593+1) ∧ 1593*(1593+1) < q ∧ q-p < 1593 :=
  ⟨2537669, 2539261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1594*(1594+1) ∧ 1594*(1594+1) < q ∧ q-p < 1594 :=
  ⟨2540869, 2542453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1595*(1595+1) ∧ 1595*(1595+1) < q ∧ q-p < 1595 :=
  ⟨2544041, 2545633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1596*(1596+1) ∧ 1596*(1596+1) < q ∧ q-p < 1596 :=
  ⟨2547247, 2548813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1597*(1597+1) ∧ 1597*(1597+1) < q ∧ q-p < 1597 :=
  ⟨2550437, 2552009, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1598*(1598+1) ∧ 1598*(1598+1) < q ∧ q-p < 1598 :=
  ⟨2553631, 2555213, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1599*(1599+1) ∧ 1599*(1599+1) < q ∧ q-p < 1599 :=
  ⟨2556821, 2558411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1600*(1600+1) ∧ 1600*(1600+1) < q ∧ q-p < 1600 :=
  ⟨2560031, 2561627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1451_1475 (k : ℕ) (hlo : 1451 ≤ k) (hhi : k ≤ 1475) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
private theorem block_1476_1500 (k : ℕ) (hlo : 1476 ≤ k) (hhi : k ≤ 1500) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1476
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
private theorem block_1501_1525 (k : ℕ) (hlo : 1501 ≤ k) (hhi : k ≤ 1525) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
private theorem block_1526_1550 (k : ℕ) (hlo : 1526 ≤ k) (hhi : k ≤ 1550) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
private theorem block_1551_1575 (k : ℕ) (hlo : 1551 ≤ k) (hhi : k ≤ 1575) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
private theorem block_1576_1600 (k : ℕ) (hlo : 1576 ≤ k) (hhi : k ≤ 1600) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600

private theorem of_range (k : ℕ) (hlo : 1451 ≤ k) (hN : k ≤ 1600) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1476 with h1476 | h1476
  · exact block_1451_1475 k hlo (Nat.lt_succ_iff.mp h1476)
  rcases Nat.lt_or_ge k 1501 with h1501 | h1501
  · exact block_1476_1500 k h1476 (Nat.lt_succ_iff.mp h1501)
  rcases Nat.lt_or_ge k 1526 with h1526 | h1526
  · exact block_1501_1525 k h1501 (Nat.lt_succ_iff.mp h1526)
  rcases Nat.lt_or_ge k 1551 with h1551 | h1551
  · exact block_1526_1550 k h1526 (Nat.lt_succ_iff.mp h1551)
  rcases Nat.lt_or_ge k 1576 with h1576 | h1576
  · exact block_1551_1575 k h1551 (Nat.lt_succ_iff.mp h1576)
  exact block_1576_1600 k h1576 hN

def H1 : Prop := ∀ k : ℕ, 1450 < k → k ≤ 1600 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1600 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1451 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1600
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1

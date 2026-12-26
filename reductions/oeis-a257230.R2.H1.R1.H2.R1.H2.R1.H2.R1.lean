import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1 at k = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1451^2 ∧ 1451^2 < q ∧ q-p < 1451 :=
  ⟨2103961, 2105407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1452^2 ∧ 1452^2 < q ∧ q-p < 1452 :=
  ⟨2106877, 2108317, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1453^2 ∧ 1453^2 < q ∧ q-p < 1453 :=
  ⟨2109791, 2111231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1454^2 ∧ 1454^2 < q ∧ q-p < 1454 :=
  ⟨2112703, 2114141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1455^2 ∧ 1455^2 < q ∧ q-p < 1455 :=
  ⟨2115629, 2117039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1456^2 ∧ 1456^2 < q ∧ q-p < 1456 :=
  ⟨2118491, 2119937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1457^2 ∧ 1457^2 < q ∧ q-p < 1457 :=
  ⟨2121403, 2122853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1458^2 ∧ 1458^2 < q ∧ q-p < 1458 :=
  ⟨2124319, 2125771, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1459^2 ∧ 1459^2 < q ∧ q-p < 1459 :=
  ⟨2127269, 2128697, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1460^2 ∧ 1460^2 < q ∧ q-p < 1460 :=
  ⟨2130169, 2131601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1461^2 ∧ 1461^2 < q ∧ q-p < 1461 :=
  ⟨2133097, 2134529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1462^2 ∧ 1462^2 < q ∧ q-p < 1462 :=
  ⟨2136011, 2137451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1463^2 ∧ 1463^2 < q ∧ q-p < 1463 :=
  ⟨2138971, 2140387, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1464^2 ∧ 1464^2 < q ∧ q-p < 1464 :=
  ⟨2141863, 2143313, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1465^2 ∧ 1465^2 < q ∧ q-p < 1465 :=
  ⟨2144783, 2146231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1466^2 ∧ 1466^2 < q ∧ q-p < 1466 :=
  ⟨2147731, 2149171, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1467^2 ∧ 1467^2 < q ∧ q-p < 1467 :=
  ⟨2150639, 2152093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1468^2 ∧ 1468^2 < q ∧ q-p < 1468 :=
  ⟨2153621, 2155057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1469^2 ∧ 1469^2 < q ∧ q-p < 1469 :=
  ⟨2156521, 2157989, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1470^2 ∧ 1470^2 < q ∧ q-p < 1470 :=
  ⟨2159449, 2160913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1471^2 ∧ 1471^2 < q ∧ q-p < 1471 :=
  ⟨2162387, 2163851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1472^2 ∧ 1472^2 < q ∧ q-p < 1472 :=
  ⟨2165327, 2166797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1473^2 ∧ 1473^2 < q ∧ q-p < 1473 :=
  ⟨2168291, 2169749, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1474^2 ∧ 1474^2 < q ∧ q-p < 1474 :=
  ⟨2171219, 2172679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1475^2 ∧ 1475^2 < q ∧ q-p < 1475 :=
  ⟨2174171, 2175629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1476^2 ∧ 1476^2 < q ∧ q-p < 1476 :=
  ⟨2177113, 2178581, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1477^2 ∧ 1477^2 < q ∧ q-p < 1477 :=
  ⟨2180071, 2181539, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1478^2 ∧ 1478^2 < q ∧ q-p < 1478 :=
  ⟨2183029, 2184491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1479^2 ∧ 1479^2 < q ∧ q-p < 1479 :=
  ⟨2185987, 2187457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1480^2 ∧ 1480^2 < q ∧ q-p < 1480 :=
  ⟨2188981, 2190403, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1481^2 ∧ 1481^2 < q ∧ q-p < 1481 :=
  ⟨2191949, 2193371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1482^2 ∧ 1482^2 < q ∧ q-p < 1482 :=
  ⟨2194879, 2196331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1483^2 ∧ 1483^2 < q ∧ q-p < 1483 :=
  ⟨2197847, 2199299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1484^2 ∧ 1484^2 < q ∧ q-p < 1484 :=
  ⟨2200799, 2202269, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1485^2 ∧ 1485^2 < q ∧ q-p < 1485 :=
  ⟨2203763, 2205233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1486^2 ∧ 1486^2 < q ∧ q-p < 1486 :=
  ⟨2206723, 2208203, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1487^2 ∧ 1487^2 < q ∧ q-p < 1487 :=
  ⟨2209693, 2211179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1488^2 ∧ 1488^2 < q ∧ q-p < 1488 :=
  ⟨2212699, 2214161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1489^2 ∧ 1489^2 < q ∧ q-p < 1489 :=
  ⟨2215667, 2217143, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1490^2 ∧ 1490^2 < q ∧ q-p < 1490 :=
  ⟨2218663, 2220151, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1491^2 ∧ 1491^2 < q ∧ q-p < 1491 :=
  ⟨2221631, 2223101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1492^2 ∧ 1492^2 < q ∧ q-p < 1492 :=
  ⟨2224627, 2226089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1493^2 ∧ 1493^2 < q ∧ q-p < 1493 :=
  ⟨2227591, 2229083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1494^2 ∧ 1494^2 < q ∧ q-p < 1494 :=
  ⟨2230549, 2232037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1495^2 ∧ 1495^2 < q ∧ q-p < 1495 :=
  ⟨2233537, 2235031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1496^2 ∧ 1496^2 < q ∧ q-p < 1496 :=
  ⟨2236573, 2238023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1497^2 ∧ 1497^2 < q ∧ q-p < 1497 :=
  ⟨2239519, 2241011, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1498^2 ∧ 1498^2 < q ∧ q-p < 1498 :=
  ⟨2242651, 2244091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1499^2 ∧ 1499^2 < q ∧ q-p < 1499 :=
  ⟨2245541, 2247019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1500^2 ∧ 1500^2 < q ∧ q-p < 1500 :=
  ⟨2248529, 2250013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1501^2 ∧ 1501^2 < q ∧ q-p < 1501 :=
  ⟨2251547, 2253023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1502^2 ∧ 1502^2 < q ∧ q-p < 1502 :=
  ⟨2254513, 2256013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1503^2 ∧ 1503^2 < q ∧ q-p < 1503 :=
  ⟨2257529, 2259029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1504^2 ∧ 1504^2 < q ∧ q-p < 1504 :=
  ⟨2260519, 2262017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1505^2 ∧ 1505^2 < q ∧ q-p < 1505 :=
  ⟨2263553, 2265049, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1506^2 ∧ 1506^2 < q ∧ q-p < 1506 :=
  ⟨2266549, 2268043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1507^2 ∧ 1507^2 < q ∧ q-p < 1507 :=
  ⟨2269601, 2271053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1508^2 ∧ 1508^2 < q ∧ q-p < 1508 :=
  ⟨2272597, 2274089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1509^2 ∧ 1509^2 < q ∧ q-p < 1509 :=
  ⟨2275583, 2277083, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1510^2 ∧ 1510^2 < q ∧ q-p < 1510 :=
  ⟨2278631, 2280107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1511^2 ∧ 1511^2 < q ∧ q-p < 1511 :=
  ⟨2281651, 2283137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1512^2 ∧ 1512^2 < q ∧ q-p < 1512 :=
  ⟨2284663, 2286149, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1513^2 ∧ 1513^2 < q ∧ q-p < 1513 :=
  ⟨2287667, 2289179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1514^2 ∧ 1514^2 < q ∧ q-p < 1514 :=
  ⟨2290721, 2292221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1515^2 ∧ 1515^2 < q ∧ q-p < 1515 :=
  ⟨2293723, 2295233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1516^2 ∧ 1516^2 < q ∧ q-p < 1516 :=
  ⟨2296781, 2298293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1517^2 ∧ 1517^2 < q ∧ q-p < 1517 :=
  ⟨2299783, 2301293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1518^2 ∧ 1518^2 < q ∧ q-p < 1518 :=
  ⟨2302841, 2304343, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1519^2 ∧ 1519^2 < q ∧ q-p < 1519 :=
  ⟨2305883, 2307367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1520^2 ∧ 1520^2 < q ∧ q-p < 1520 :=
  ⟨2308903, 2310421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1521^2 ∧ 1521^2 < q ∧ q-p < 1521 :=
  ⟨2311957, 2313461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1522^2 ∧ 1522^2 < q ∧ q-p < 1522 :=
  ⟨2314969, 2316487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1523^2 ∧ 1523^2 < q ∧ q-p < 1523 :=
  ⟨2318021, 2319533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1524^2 ∧ 1524^2 < q ∧ q-p < 1524 :=
  ⟨2321057, 2322577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1525^2 ∧ 1525^2 < q ∧ q-p < 1525 :=
  ⟨2324117, 2325629, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1526^2 ∧ 1526^2 < q ∧ q-p < 1526 :=
  ⟨2327173, 2328691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1527^2 ∧ 1527^2 < q ∧ q-p < 1527 :=
  ⟨2330221, 2331733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1528^2 ∧ 1528^2 < q ∧ q-p < 1528 :=
  ⟨2333293, 2334793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1529^2 ∧ 1529^2 < q ∧ q-p < 1529 :=
  ⟨2336333, 2337851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1530^2 ∧ 1530^2 < q ∧ q-p < 1530 :=
  ⟨2339417, 2340911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1531^2 ∧ 1531^2 < q ∧ q-p < 1531 :=
  ⟨2342437, 2343967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1532^2 ∧ 1532^2 < q ∧ q-p < 1532 :=
  ⟨2345501, 2347031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1533^2 ∧ 1533^2 < q ∧ q-p < 1533 :=
  ⟨2348569, 2350093, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1534^2 ∧ 1534^2 < q ∧ q-p < 1534 :=
  ⟨2351641, 2353159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1535^2 ∧ 1535^2 < q ∧ q-p < 1535 :=
  ⟨2354731, 2356259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1536^2 ∧ 1536^2 < q ∧ q-p < 1536 :=
  ⟨2357791, 2359303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1537^2 ∧ 1537^2 < q ∧ q-p < 1537 :=
  ⟨2360887, 2362411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1538^2 ∧ 1538^2 < q ∧ q-p < 1538 :=
  ⟨2363927, 2365457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1539^2 ∧ 1539^2 < q ∧ q-p < 1539 :=
  ⟨2366989, 2368523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1540^2 ∧ 1540^2 < q ∧ q-p < 1540 :=
  ⟨2370073, 2371609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1541^2 ∧ 1541^2 < q ∧ q-p < 1541 :=
  ⟨2373167, 2374699, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1542^2 ∧ 1542^2 < q ∧ q-p < 1542 :=
  ⟨2376229, 2377769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1543^2 ∧ 1543^2 < q ∧ q-p < 1543 :=
  ⟨2379317, 2380853, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1544^2 ∧ 1544^2 < q ∧ q-p < 1544 :=
  ⟨2382407, 2383943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1545^2 ∧ 1545^2 < q ∧ q-p < 1545 :=
  ⟨2385499, 2387039, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1546^2 ∧ 1546^2 < q ∧ q-p < 1546 :=
  ⟨2388583, 2390117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1547^2 ∧ 1547^2 < q ∧ q-p < 1547 :=
  ⟨2391691, 2393233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1548^2 ∧ 1548^2 < q ∧ q-p < 1548 :=
  ⟨2394787, 2396309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1549^2 ∧ 1549^2 < q ∧ q-p < 1549 :=
  ⟨2397869, 2399407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1550^2 ∧ 1550^2 < q ∧ q-p < 1550 :=
  ⟨2400971, 2402501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1551^2 ∧ 1551^2 < q ∧ q-p < 1551 :=
  ⟨2404079, 2405621, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1552^2 ∧ 1552^2 < q ∧ q-p < 1552 :=
  ⟨2407177, 2408723, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1553^2 ∧ 1553^2 < q ∧ q-p < 1553 :=
  ⟨2410271, 2411821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1554^2 ∧ 1554^2 < q ∧ q-p < 1554 :=
  ⟨2413373, 2414921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1555^2 ∧ 1555^2 < q ∧ q-p < 1555 :=
  ⟨2416487, 2418037, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1556^2 ∧ 1556^2 < q ∧ q-p < 1556 :=
  ⟨2419583, 2421137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1557^2 ∧ 1557^2 < q ∧ q-p < 1557 :=
  ⟨2422703, 2424259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1558^2 ∧ 1558^2 < q ∧ q-p < 1558 :=
  ⟨2425837, 2427371, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1559^2 ∧ 1559^2 < q ∧ q-p < 1559 :=
  ⟨2428931, 2430487, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1560^2 ∧ 1560^2 < q ∧ q-p < 1560 :=
  ⟨2432077, 2433631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1561^2 ∧ 1561^2 < q ∧ q-p < 1561 :=
  ⟨2435179, 2436739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1562^2 ∧ 1562^2 < q ∧ q-p < 1562 :=
  ⟨2438321, 2439881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1563^2 ∧ 1563^2 < q ∧ q-p < 1563 :=
  ⟨2441431, 2442971, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1564^2 ∧ 1564^2 < q ∧ q-p < 1564 :=
  ⟨2444537, 2446097, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1565^2 ∧ 1565^2 < q ∧ q-p < 1565 :=
  ⟨2447681, 2449231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1566^2 ∧ 1566^2 < q ∧ q-p < 1566 :=
  ⟨2450807, 2452357, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1567^2 ∧ 1567^2 < q ∧ q-p < 1567 :=
  ⟨2453999, 2455499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1568^2 ∧ 1568^2 < q ∧ q-p < 1568 :=
  ⟨2457073, 2458633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1569^2 ∧ 1569^2 < q ∧ q-p < 1569 :=
  ⟨2460217, 2461769, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1570^2 ∧ 1570^2 < q ∧ q-p < 1570 :=
  ⟨2463359, 2464901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1571^2 ∧ 1571^2 < q ∧ q-p < 1571 :=
  ⟨2466481, 2468047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1572^2 ∧ 1572^2 < q ∧ q-p < 1572 :=
  ⟨2469637, 2471201, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1573^2 ∧ 1573^2 < q ∧ q-p < 1573 :=
  ⟨2472823, 2474383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1574^2 ∧ 1574^2 < q ∧ q-p < 1574 :=
  ⟨2475959, 2477521, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1575^2 ∧ 1575^2 < q ∧ q-p < 1575 :=
  ⟨2479117, 2480663, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1576^2 ∧ 1576^2 < q ∧ q-p < 1576 :=
  ⟨2482237, 2483777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1577^2 ∧ 1577^2 < q ∧ q-p < 1577 :=
  ⟨2485381, 2486951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1578^2 ∧ 1578^2 < q ∧ q-p < 1578 :=
  ⟨2488537, 2490091, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1579^2 ∧ 1579^2 < q ∧ q-p < 1579 :=
  ⟨2491681, 2493259, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1580^2 ∧ 1580^2 < q ∧ q-p < 1580 :=
  ⟨2494823, 2496401, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1581^2 ∧ 1581^2 < q ∧ q-p < 1581 :=
  ⟨2498009, 2499577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1582^2 ∧ 1582^2 < q ∧ q-p < 1582 :=
  ⟨2501171, 2502733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1583^2 ∧ 1583^2 < q ∧ q-p < 1583 :=
  ⟨2504323, 2505901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1584^2 ∧ 1584^2 < q ∧ q-p < 1584 :=
  ⟨2507489, 2509061, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1585^2 ∧ 1585^2 < q ∧ q-p < 1585 :=
  ⟨2510653, 2512229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1586^2 ∧ 1586^2 < q ∧ q-p < 1586 :=
  ⟨2513827, 2515397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1587^2 ∧ 1587^2 < q ∧ q-p < 1587 :=
  ⟨2516993, 2518577, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1588^2 ∧ 1588^2 < q ∧ q-p < 1588 :=
  ⟨2520169, 2521747, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1589^2 ∧ 1589^2 < q ∧ q-p < 1589 :=
  ⟨2523343, 2524927, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1590^2 ∧ 1590^2 < q ∧ q-p < 1590 :=
  ⟨2526541, 2528129, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1591^2 ∧ 1591^2 < q ∧ q-p < 1591 :=
  ⟨2529707, 2531293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1592^2 ∧ 1592^2 < q ∧ q-p < 1592 :=
  ⟨2532883, 2534471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1593^2 ∧ 1593^2 < q ∧ q-p < 1593 :=
  ⟨2536067, 2537653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1594^2 ∧ 1594^2 < q ∧ q-p < 1594 :=
  ⟨2539261, 2540849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1595^2 ∧ 1595^2 < q ∧ q-p < 1595 :=
  ⟨2542453, 2544029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1596^2 ∧ 1596^2 < q ∧ q-p < 1596 :=
  ⟨2545657, 2547247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1597^2 ∧ 1597^2 < q ∧ q-p < 1597 :=
  ⟨2548849, 2550437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1598^2 ∧ 1598^2 < q ∧ q-p < 1598 :=
  ⟨2552021, 2553611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1599^2 ∧ 1599^2 < q ∧ q-p < 1599 :=
  ⟨2555213, 2556803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1600^2 ∧ 1600^2 < q ∧ q-p < 1600 :=
  ⟨2558429, 2560021, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1451_1475 (k : ℕ) (hlo : 1451 ≤ k) (hhi : k ≤ 1475) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 1450 < k → k ≤ 1600 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1600 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1451 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1600
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1

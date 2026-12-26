import OMAReductions.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a154800.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1534 (cases in [1385, 1534]). -/

namespace OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1385 (hp : ¬ (8309).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1385 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1382, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1386 (hp : ¬ (8315).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1386 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1385, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1387 (hp : ¬ (8321).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1387 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1388 (hp : ¬ (8327).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1388 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1389 (hp : ¬ (8333).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1389 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1390 (hp : ¬ (8339).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1390 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1391 (hp : ¬ (8345).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1391 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1388, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1392 (hp : ¬ (8351).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1392 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1393 (hp : ¬ (8357).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1393 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1392, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1394 (hp : ¬ (8363).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1394 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8363) hp
private theorem exists_1395 (hp : ¬ (8369).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1395 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8369) hp
private theorem exists_1396 (hp : ¬ (8375).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1396 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1386, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1397 (hp : ¬ (8381).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1397 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1398 (hp : ¬ (8387).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1398 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8387) hp
private theorem exists_1399 (hp : ¬ (8393).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1399 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1400 (hp : ¬ (8399).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1400 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1401 (hp : ¬ (8405).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1401 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (hp : ¬ (8411).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1402 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1396, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (hp : ¬ (8417).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1403 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1398, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (hp : ¬ (8423).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1404 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8423) hp
private theorem exists_1405 (hp : ¬ (8429).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1405 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8429) hp
private theorem exists_1406 (hp : ¬ (8435).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1406 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (hp : ¬ (8441).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1407 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1405, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (hp : ¬ (8447).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1408 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8447) hp
private theorem exists_1409 (hp : ¬ (8453).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1409 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (hp : ¬ (8459).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1410 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1407, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (hp : ¬ (8465).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1411 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (hp : ¬ (8471).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1412 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (hp : ¬ (8477).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1413 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (hp : ¬ (8483).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1414 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (hp : ¬ (8489).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1415 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (hp : ¬ (8495).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1416 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (hp : ¬ (8501).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1417 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8501) hp
private theorem exists_1418 (hp : ¬ (8507).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1418 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1411, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (hp : ¬ (8513).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1419 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8513) hp
private theorem exists_1420 (hp : ¬ (8519).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1420 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨10, 1410, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (hp : ¬ (8525).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1421 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (hp : ¬ (8531).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1422 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (hp : ¬ (8537).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1423 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8537) hp
private theorem exists_1424 (hp : ¬ (8543).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1424 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8543) hp
private theorem exists_1425 (hp : ¬ (8549).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1425 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (hp : ¬ (8555).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1426 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (hp : ¬ (8561).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1427 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨6, 1421, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (hp : ¬ (8567).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1428 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (hp : ¬ (8573).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1429 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8573) hp
private theorem exists_1430 (hp : ¬ (8579).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1430 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (hp : ¬ (8585).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1431 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (hp : ¬ (8591).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1432 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (hp : ¬ (8597).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1433 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8597) hp
private theorem exists_1434 (hp : ¬ (8603).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1434 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (hp : ¬ (8609).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1435 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8609) hp
private theorem exists_1436 (hp : ¬ (8615).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1436 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (hp : ¬ (8621).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1437 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1430, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (hp : ¬ (8627).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1438 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8627) hp
private theorem exists_1439 (hp : ¬ (8633).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1439 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (hp : ¬ (8639).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1440 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1438, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (hp : ¬ (8645).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1441 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1440, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (hp : ¬ (8651).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1442 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (hp : ¬ (8657).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1443 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (hp : ¬ (8663).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1444 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8663) hp
private theorem exists_1445 (hp : ¬ (8669).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1445 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8669) hp
private theorem exists_1446 (hp : ¬ (8675).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1446 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1441, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (hp : ¬ (8681).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1447 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8681) hp
private theorem exists_1448 (hp : ¬ (8687).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1448 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1446, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (hp : ¬ (8693).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1449 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8693) hp
private theorem exists_1450 (hp : ¬ (8699).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1450 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8699) hp
private theorem exists_1451 (hp : ¬ (8705).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1451 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1448, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (hp : ¬ (8711).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1452 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (hp : ¬ (8717).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1453 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1452, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (hp : ¬ (8723).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1454 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (hp : ¬ (8729).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1455 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (hp : ¬ (8735).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1456 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (hp : ¬ (8741).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1457 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8741) hp
private theorem exists_1458 (hp : ¬ (8747).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1458 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8747) hp
private theorem exists_1459 (hp : ¬ (8753).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1459 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8753) hp
private theorem exists_1460 (hp : ¬ (8759).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1460 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1455, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (hp : ¬ (8765).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1461 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1460, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (hp : ¬ (8771).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1462 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1460, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (hp : ¬ (8777).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1463 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1460, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (hp : ¬ (8783).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1464 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8783) hp
private theorem exists_1465 (hp : ¬ (8789).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1465 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (hp : ¬ (8795).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1466 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1463, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (hp : ¬ (8801).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1467 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1460, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (hp : ¬ (8807).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1468 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8807) hp
private theorem exists_1469 (hp : ¬ (8813).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1469 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1467, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (hp : ¬ (8819).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1470 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8819) hp
private theorem exists_1471 (hp : ¬ (8825).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1471 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (hp : ¬ (8831).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1472 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8831) hp
private theorem exists_1473 (hp : ¬ (8837).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1473 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8837) hp
private theorem exists_1474 (hp : ¬ (8843).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1474 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (hp : ¬ (8849).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1475 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8849) hp
private theorem exists_1476 (hp : ¬ (8855).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1476 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1473, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (hp : ¬ (8861).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1477 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8861) hp
private theorem exists_1478 (hp : ¬ (8867).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1478 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8867) hp
private theorem exists_1479 (hp : ¬ (8873).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1479 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (hp : ¬ (8879).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1480 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1477, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (hp : ¬ (8885).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1481 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨11, 1470, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (hp : ¬ (8891).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1482 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 (hp : ¬ (8897).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1483 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (hp : ¬ (8903).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1484 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (hp : ¬ (8909).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1485 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (hp : ¬ (8915).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1486 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 (hp : ¬ (8921).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1487 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (hp : ¬ (8927).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1488 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (hp : ¬ (8933).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1489 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8933) hp
private theorem exists_1490 (hp : ¬ (8939).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1490 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (hp : ¬ (8945).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1491 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (hp : ¬ (8951).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1492 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8951) hp
private theorem exists_1493 (hp : ¬ (8957).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1493 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1490, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (hp : ¬ (8963).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1494 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8963) hp
private theorem exists_1495 (hp : ¬ (8969).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1495 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8969) hp
private theorem exists_1496 (hp : ¬ (8975).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1496 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (hp : ¬ (8981).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1497 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (hp : ¬ (8987).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1498 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1495, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (hp : ¬ (8993).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1499 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨11, 1488, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (hp : ¬ (8999).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1500 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 8999) hp
private theorem exists_1501 (hp : ¬ (9005).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1501 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1500, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (hp : ¬ (9011).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1502 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9011) hp
private theorem exists_1503 (hp : ¬ (9017).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1503 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1502, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (hp : ¬ (9023).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1504 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1502, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 (hp : ¬ (9029).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1505 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9029) hp
private theorem exists_1506 (hp : ¬ (9035).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1506 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1501, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 (hp : ¬ (9041).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1507 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9041) hp
private theorem exists_1508 (hp : ¬ (9047).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1508 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1507, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (hp : ¬ (9053).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1509 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1508, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (hp : ¬ (9059).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1510 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9059) hp
private theorem exists_1511 (hp : ¬ (9065).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1511 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1508, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (hp : ¬ (9071).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1512 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (hp : ¬ (9077).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1513 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (hp : ¬ (9083).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1514 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (hp : ¬ (9089).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1515 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨7, 1508, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (hp : ¬ (9095).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1516 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1515, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (hp : ¬ (9101).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1517 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1515, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (hp : ¬ (9107).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1518 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1517, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (hp : ¬ (9113).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1519 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (hp : ¬ (9119).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1520 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (hp : ¬ (9125).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1521 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1518, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (hp : ¬ (9131).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1522 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1521, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 (hp : ¬ (9137).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1523 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9137) hp
private theorem exists_1524 (hp : ¬ (9143).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1524 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (hp : ¬ (9149).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1525 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨3, 1522, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (hp : ¬ (9155).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1526 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1525, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 (hp : ¬ (9161).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1527 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9161) hp
private theorem exists_1528 (hp : ¬ (9167).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1528 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1526, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (hp : ¬ (9173).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1529 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9173) hp
private theorem exists_1530 (hp : ¬ (9179).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1530 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨5, 1525, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 (hp : ¬ (9185).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1531 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1530, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (hp : ¬ (9191).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1532 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨1, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 (hp : ¬ (9197).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1533 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  ⟨2, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (hp : ¬ (9203).Prime) : ∃ a b : ℕ, a < b ∧ a + b = 1534 ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime :=
  absurd (by norm_num : Nat.Prime 9203) hp

private theorem block_1385_1409 (k : ℕ) (hlo : 1385 ≤ k) (hhi : k ≤ 1409) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1385 h0
  · exact exists_1386 h0
  · exact exists_1387 h0
  · exact exists_1388 h0
  · exact exists_1389 h0
  · exact exists_1390 h0
  · exact exists_1391 h0
  · exact exists_1392 h0
  · exact exists_1393 h0
  · exact exists_1394 h0
  · exact exists_1395 h0
  · exact exists_1396 h0
  · exact exists_1397 h0
  · exact exists_1398 h0
  · exact exists_1399 h0
  · exact exists_1400 h0
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
private theorem block_1410_1434 (k : ℕ) (hlo : 1410 ≤ k) (hhi : k ≤ 1434) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
  · exact exists_1434 h0
private theorem block_1435_1459 (k : ℕ) (hlo : 1435 ≤ k) (hhi : k ≤ 1459) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1435 h0
  · exact exists_1436 h0
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
  · exact exists_1459 h0
private theorem block_1460_1484 (k : ℕ) (hlo : 1460 ≤ k) (hhi : k ≤ 1484) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1460 h0
  · exact exists_1461 h0
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
private theorem block_1485_1509 (k : ℕ) (hlo : 1485 ≤ k) (hhi : k ≤ 1509) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
private theorem block_1510_1534 (k : ℕ) (hlo : 1510 ≤ k) (hhi : k ≤ 1534) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  interval_cases k
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0

private theorem of_range (k : ℕ) (hlo : 1385 ≤ k) (hN : k ≤ 1534) (h0 : ¬ (6 * k - 1).Prime) :
    ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime := by
  rcases Nat.lt_or_ge k 1410 with h1410 | h1410
  · exact block_1385_1409 k hlo (Nat.lt_succ_iff.mp h1410) h0
  rcases Nat.lt_or_ge k 1435 with h1435 | h1435
  · exact block_1410_1434 k h1410 (Nat.lt_succ_iff.mp h1435) h0
  rcases Nat.lt_or_ge k 1460 with h1460 | h1460
  · exact block_1435_1459 k h1435 (Nat.lt_succ_iff.mp h1460) h0
  rcases Nat.lt_or_ge k 1485 with h1485 | h1485
  · exact block_1460_1484 k h1460 (Nat.lt_succ_iff.mp h1485) h0
  rcases Nat.lt_or_ge k 1510 with h1510 | h1510
  · exact block_1485_1509 k h1485 (Nat.lt_succ_iff.mp h1510) h0
  exact block_1510_1534 k h1510 hN h0

def H1 : Prop := ∀ k : ℕ, 1384 < k → k ≤ 1534 → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

def H2 : Prop := ∀ k : ℕ, 1534 < k → ¬ (6 * k - 1).Prime → ∃ a b : ℕ, a < b ∧ a + b = k ∧ (6 * a + 1).Prime ∧ (6 * b + 1).Prime

theorem H1_holds : H1 := by
  intro k hlo hhi h0
  have hl : 1385 ≤ k := by omega
  exact of_range k hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo a0
  by_cases hle : k ≤ 1534
  · exact h1 k hlo hle a0
  · exact h2 k (by omega) a0

end OMA.R_oeis_a154800_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

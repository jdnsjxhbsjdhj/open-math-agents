import OMAReductions.R_mse_5099977_R1_H2_R1_H2_R1

/-!
For the tail n > 1300, certify witnesses through 1700. Above 1700,
k = 1 settles the case of prime n + 1. Otherwise n + k must be odd.
Once n + k is prime, small prime factors of n(n² - 1) can never
obstruct the primality of nk + 1.

Source: https://math.stackexchange.com/questions/5099977
Parent: https://lefttosolve.com/r/97129
-/

namespace OMA.R_mse_5099977_R1_H2_R1_H2_R1_H2_R1

-- If q divides both nk + 1 and n² - 1, then it divides n(n + k).
-- The same argument with the roles reversed removes factors of k(k² - 1).
private theorem omitFactor {a b q : ℕ} (ha : 1 ≤ a) (hp : (a + b).Prime)
    (hq : q.Prime) (hlt : q < a + b) (hd : q ∣ a * b + 1) :
    ¬ q ∣ a * (a ^ 2 - 1) := by
  have hna : ¬ q ∣ a := by
    intro h
    exact hq.not_dvd_one (by simpa using Nat.dvd_sub hd (dvd_mul_of_dvd_left h b))
  apply hq.not_dvd_mul hna
  intro hs
  have he : a * (a + b) = a ^ 2 - 1 + (a * b + 1) := by
    have hsq : 1 ≤ a ^ 2 := by nlinarith
    rw [show a * (a + b) = a ^ 2 + a * b by ring]
    omega
  have hdiv : q ∣ a * (a + b) := by rw [he]; exact dvd_add hs hd
  have hsum := (hq.dvd_mul.mp hdiv).resolve_left hna
  exact (hp.eq_one_or_self_of_dvd q hsum).elim hq.ne_one (ne_of_lt hlt)

-- The test is exact for each admissible k, under the original upper bound.
private theorem sieve_iff {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hle : k ≤ n)
    (hp : (n + k).Prime) :
    (n * k + 1).Prime ↔
      ∀ q : ℕ, q.Prime → q ^ 2 ≤ n * k + 1 →
        ¬ q ∣ n * (n ^ 2 - 1) → ¬ q ∣ k * (k ^ 2 - 1) → ¬ q ∣ n * k + 1 := by
  have hbig : n ≤ n * k := by simpa using Nat.mul_le_mul_left n hk
  have cut : ∀ q : ℕ, q ^ 2 ≤ n * k + 1 → q ≤ n := by
    intro q hsq
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show n + 1 ≤ q by omega) 2
    nlinarith [Nat.mul_le_mul_left n hle]
  constructor
  · intro hm q hq hsq _ _ hd
    have h := cut q hsq
    exact (hm.eq_one_or_self_of_dvd q hd).elim hq.ne_one (by omega)
  · intro hs
    by_contra hc
    let q := (n * k + 1).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hsq : q ^ 2 ≤ n * k + 1 := Nat.minFac_sq_le_self (by omega) hc
    have hd : q ∣ n * k + 1 := Nat.minFac_dvd _
    have h := cut q hsq
    refine hs q hq hsq ?_ ?_ hd
    · exact omitFactor (by omega) hp hq (by omega) hd
    · exact omitFactor hk (by rwa [add_comm]) hq (by omega) (by rwa [mul_comm])

-- Each row contains sixteen consecutive values of n.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem block (i : Fin 25) (j : Fin 16) :
    let n := 1301 + 16 * i.val + j.val
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  dsimp only
  fin_cases i
  · -- 1301 through 1316
    fin_cases j
    · exact ⟨20, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨63, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨50, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨5, by norm_num⟩
  · -- 1317 through 1332
    fin_cases j
    · exact ⟨10, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨42, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨59, by norm_num⟩
    · exact ⟨76, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨101, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨29, by norm_num⟩
  · -- 1333 through 1348
    fin_cases j
    · exact ⟨90, by norm_num⟩
    · exact ⟨39, by norm_num⟩
    · exact ⟨104, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨33, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨51, by norm_num⟩
  · -- 1349 through 1364
    fin_cases j
    · exact ⟨12, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨21, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨51, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  · -- 1365 through 1380
    fin_cases j
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨94, by norm_num⟩
    · exact ⟨31, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1381 through 1396
    fin_cases j
    · exact ⟨18, by norm_num⟩
    · exact ⟨41, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨43, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨46, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨41, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨13, by norm_num⟩
  · -- 1397 through 1412
    fin_cases j
    · exact ⟨30, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨21, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨43, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨69, by norm_num⟩
  · -- 1413 through 1428
    fin_cases j
    · exact ⟨26, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1429 through 1444
    fin_cases j
    · exact ⟨4, by norm_num⟩
    · exact ⟨41, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨15, by norm_num⟩
  · -- 1445 through 1460
    fin_cases j
    · exact ⟨14, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨39, by norm_num⟩
    · exact ⟨62, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨11, by norm_num⟩
  · -- 1461 through 1476
    fin_cases j
    · exact ⟨20, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨7, by norm_num⟩
  · -- 1477 through 1492
    fin_cases j
    · exact ⟨6, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨59, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨32, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1493 through 1508
    fin_cases j
    · exact ⟨56, by norm_num⟩
    · exact ⟨55, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨21, by norm_num⟩
    · exact ⟨76, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨15, by norm_num⟩
  · -- 1509 through 1524
    fin_cases j
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨59, by norm_num⟩
  · -- 1525 through 1540
    fin_cases j
    · exact ⟨6, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨21, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  · -- 1541 through 1556
    fin_cases j
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨66, by norm_num⟩
    · exact ⟨39, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨11, by norm_num⟩
  · -- 1557 through 1572
    fin_cases j
    · exact ⟨14, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨21, by norm_num⟩
    · exact ⟨46, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨39, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨11, by norm_num⟩
  · -- 1573 through 1588
    fin_cases j
    · exact ⟨6, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨24, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨23, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨9, by norm_num⟩
  · -- 1589 through 1604
    fin_cases j
    · exact ⟨8, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨3, by norm_num⟩
  · -- 1605 through 1620
    fin_cases j
    · exact ⟨4, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1621 through 1636
    fin_cases j
    · exact ⟨46, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨40, by norm_num⟩
    · exact ⟨33, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨36, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨30, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1637 through 1652
    fin_cases j
    · exact ⟨56, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨28, by norm_num⟩
    · exact ⟨27, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨19, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨45, by norm_num⟩
    · exact ⟨14, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨15, by norm_num⟩
  · -- 1653 through 1668
    fin_cases j
    · exact ⟨14, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨66, by norm_num⟩
    · exact ⟨5, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨54, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  · -- 1669 through 1684
    fin_cases j
    · exact ⟨54, by norm_num⟩
    · exact ⟨63, by norm_num⟩
    · exact ⟨38, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨20, by norm_num⟩
    · exact ⟨25, by norm_num⟩
    · exact ⟨34, by norm_num⟩
    · exact ⟨17, by norm_num⟩
    · exact ⟨16, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨18, by norm_num⟩
    · exact ⟨13, by norm_num⟩
    · exact ⟨12, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨13, by norm_num⟩
  · -- 1685 through 1700
    fin_cases j
    · exact ⟨36, by norm_num⟩
    · exact ⟨35, by norm_num⟩
    · exact ⟨10, by norm_num⟩
    · exact ⟨9, by norm_num⟩
    · exact ⟨8, by norm_num⟩
    · exact ⟨7, by norm_num⟩
    · exact ⟨42, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨6, by norm_num⟩
    · exact ⟨15, by norm_num⟩
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨26, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨22, by norm_num⟩
    · exact ⟨33, by norm_num⟩

private theorem initial (n : ℕ) (hl : 1300 < n) (hu : n ≤ 1700) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧ (n * k + 1).Prime := by
  let i : Fin 25 := ⟨(n - 1301) / 16, by omega⟩
  let j : Fin 16 := ⟨(n - 1301) % 16, by omega⟩
  have he : 1301 + 16 * i.val + j.val = n := by dsimp [i, j]; omega
  have h := block i j
  dsimp only at h
  rw [he] at h
  exact h

def H1 : Prop :=
  ∀ n : ℕ, 1700 < n → ¬ (n + 1).Prime → n % 2 = 0 →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ k % 2 = 1 ∧ (n + k).Prime ∧
      ∀ q : ℕ, q.Prime → q ^ 2 ≤ n * k + 1 →
        ¬ q ∣ n * (n ^ 2 - 1) → ¬ q ∣ k * (k ^ 2 - 1) → ¬ q ∣ n * k + 1

def H2 : Prop :=
  ∀ n : ℕ, 1700 < n → ¬ (n + 1).Prime → n % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ k % 2 = 0 ∧ (n + k).Prime ∧
      ∀ q : ℕ, q.Prime → q ^ 2 ≤ n * k + 1 →
        ¬ q ∣ n * (n ^ 2 - 1) → ¬ q ∣ k * (k ^ 2 - 1) → ¬ q ∣ n * k + 1

theorem main : H1 → H2 → OMA.R_mse_5099977_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn
  by_cases hb : n ≤ 1700
  · exact initial n hn hb
  by_cases h : (n + 1).Prime
  · exact ⟨1, le_rfl, by omega, h, by simpa using h⟩
  have hw : ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ∧ (n + k).Prime ∧
      ∀ q : ℕ, q.Prime → q ^ 2 ≤ n * k + 1 →
        ¬ q ∣ n * (n ^ 2 - 1) → ¬ q ∣ k * (k ^ 2 - 1) → ¬ q ∣ n * k + 1 := by
    by_cases he : n % 2 = 0
    · obtain ⟨k, hk, hl, _, hp, hs⟩ := h1 n (by omega) h he
      exact ⟨k, hk, hl, hp, hs⟩
    · obtain ⟨k, hk, hl, _, hp, hs⟩ := h2 n (by omega) h (by omega)
      exact ⟨k, hk, hl, hp, hs⟩
  obtain ⟨k, hk, hl, hp, hs⟩ := hw
  exact ⟨k, by omega, hl, hp, (sieve_iff (by omega) (by omega) hl hp).mpr hs⟩

end OMA.R_mse_5099977_R1_H2_R1_H2_R1_H2_R1

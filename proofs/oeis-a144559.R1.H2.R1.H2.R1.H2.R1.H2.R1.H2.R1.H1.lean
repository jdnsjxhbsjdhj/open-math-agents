import OMAReductions.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `oeis-a144559.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
Every integer `n` with `1604 < n ≤ 1754` can be written as `p + Nat.fib a + Nat.fib b`
where `p` is an odd prime, `Nat.fib a` is odd, and `0 < Nat.fib b`.

We verify explicit witnesses `(p, a, b)` for each `n ∈ [1605, 1754]` using a precomputed
Fibonacci table for indices `< 18` and trial division up to `41` (`43^2 = 1849 > 1754`).
-/

namespace OMA.Proof_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

private def fibTable : Array ℕ :=
  #[0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597]

private theorem fib_eq_table : ∀ k : Fin 18, Nat.fib k.1 = fibTable.getD k.1 0 := by
  decide

private def isOddPrime42 (p : ℕ) : Bool :=
  3 ≤ p && p < 1849 && p % 2 == 1 &&
    (List.range 20).all (fun j =>
      let d := 2 * j + 3
      p == d || p % d != 0)

private theorem isOddPrime42_spec (p : ℕ) (h : isOddPrime42 p = true) :
    p.Prime ∧ p ≠ 2 := by
  unfold isOddPrime42 at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ⟨⟨⟨hp3, hp1849⟩, hp_odd⟩, hdvd_check⟩
  refine ⟨?_, by omega⟩
  by_contra hnp
  set q := p.minFac with hq_def
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hq_lt : q < 43 := by nlinarith
  have hq_ge2 : 2 ≤ q := hq_prime.two_le
  have hq_ne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hq_dvd
    omega
  have hq_odd : q % 2 = 1 := by
    by_contra hne
    have h2q : 2 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_prime).mp h2q
    exact hq_ne2 this.symm
  have hj_lt : (q - 3) / 2 < 20 := by omega
  have hj_eq : 2 * ((q - 3) / 2) + 3 = q := by omega
  have hchk := hdvd_check ((q - 3) / 2) hj_lt
  rw [hj_eq] at hchk
  rcases hchk with hpq | hmod
  · rw [hpq] at hnp
    exact hnp hq_prime
  · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hq_dvd)

private def checkTriple (n : ℕ) (w : ℕ × ℕ × ℕ) : Bool :=
  let p := w.1
  let a := w.2.1
  let b := w.2.2
  isOddPrime42 p && a < 18 && b < 18 &&
    fibTable.getD a 0 % 2 == 1 && 0 < fibTable.getD b 0 &&
    p + fibTable.getD a 0 + fibTable.getD b 0 == n

private theorem of_checkTriple {n : ℕ} {w : ℕ × ℕ × ℕ} (h : checkTriple n w = true) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧
      p + Nat.fib a + Nat.fib b = n := by
  rcases w with ⟨p, a, b⟩
  unfold checkTriple at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hp_chk, ha⟩, hb⟩, hfa_odd⟩, hfb_pos⟩, hsum⟩
  obtain ⟨hp_prime, hp_ne2⟩ := isOddPrime42_spec p hp_chk
  have hfa : Nat.fib a = fibTable.getD a 0 := fib_eq_table ⟨a, ha⟩
  have hfb : Nat.fib b = fibTable.getD b 0 := fib_eq_table ⟨b, hb⟩
  refine ⟨p, a, b, hp_prime, hp_ne2, ?_, ?_, ?_⟩
  · rw [hfa, Nat.odd_iff]
    exact hfa_odd
  · rw [hfb]
    exact hfb_pos
  · rw [hfa, hfb]
    exact hsum

private def witnesses1 : Array (ℕ × ℕ × ℕ) :=
#[
  (1601, 1, 4), (1597, 1, 6), (1601, 1, 5), (997, 1, 15), (1607, 1, 1),
  (1607, 1, 3), (1609, 1, 1), (1609, 1, 3), (1609, 1, 4), (1579, 1, 9),
  (1613, 1, 1), (1613, 1, 3), (1613, 1, 4), (1609, 1, 6), (1613, 1, 5),
  (1009, 1, 15), (1619, 1, 1), (1619, 1, 3), (1621, 1, 1), (1621, 1, 3),
  (1621, 1, 4), (1481, 1, 12), (1621, 1, 5), (1619, 1, 6), (1627, 1, 1),
  (1627, 1, 3), (1627, 1, 4), (1597, 1, 9), (1627, 1, 5), (1489, 1, 12),
  (1621, 1, 7), (1627, 1, 6), (1259, 1, 14), (1493, 1, 12), (1637, 1, 1),
  (1637, 1, 3), (1637, 1, 4), (1607, 1, 9), (1637, 1, 5), (1609, 1, 9),
  (47, 1, 17), (1637, 1, 6), (659, 1, 16), (1613, 1, 9), (1627, 1, 8),
  (1039, 1, 15), (1637, 1, 7), (1039, 4, 15), (1597, 1, 10), (1619, 1, 9),
  (1277, 1, 14), (1621, 1, 9), (1601, 1, 10), (1621, 4, 9), (1657, 1, 1),
  (1657, 1, 3), (1657, 1, 4), (1627, 1, 9), (1657, 1, 5), (1627, 4, 9),
  (1663, 1, 1), (1663, 1, 3), (1663, 1, 4), (1523, 1, 12), (1667, 1, 1),
  (1667, 1, 3), (1669, 1, 1), (1669, 1, 3), (1669, 1, 4), (1063, 1, 15),
  (1669, 1, 5), (1667, 1, 6), (1663, 1, 7), (1669, 1, 6), (1657, 1, 8)
]

private def witnesses2 : Array (ℕ × ℕ × ℕ) :=
#[
  (1069, 1, 15), (1667, 1, 7), (1069, 4, 15), (1669, 1, 7), (1069, 5, 15),
  (1663, 1, 8), (1063, 7, 15), (1597, 1, 11), (1543, 1, 12), (1667, 1, 8),
  (1543, 4, 12), (1669, 1, 8), (1657, 1, 9), (1637, 1, 10), (1549, 1, 12),
  (1693, 1, 1), (1693, 1, 3), (1693, 1, 4), (1663, 1, 9), (1697, 1, 1),
  (1697, 1, 3), (1699, 1, 1), (1699, 1, 3), (1699, 1, 4), (1669, 1, 9),
  (1699, 1, 5), (1697, 1, 6), (1693, 1, 7), (1699, 1, 6), (1619, 1, 11),
  (1699, 4, 6), (1709, 1, 1), (1709, 1, 3), (1709, 1, 4), (1103, 1, 15),
  (1709, 1, 5), (1571, 1, 12), (1627, 1, 11), (1709, 1, 6), (1697, 1, 8),
  (1109, 1, 15), (1699, 1, 8), (1109, 4, 15), (1721, 1, 1), (1721, 1, 3),
  (1723, 1, 1), (1723, 1, 3), (1723, 1, 4), (1693, 1, 9), (1723, 1, 5),
  (1721, 1, 6), (1709, 1, 8), (1723, 1, 6), (1499, 1, 13), (1699, 1, 9),
  (1733, 1, 1), (1733, 1, 3), (1733, 1, 4), (1733, 4, 3), (1733, 1, 5),
  (1129, 1, 15), (1733, 4, 5), (1733, 1, 6), (1741, 1, 1), (1741, 1, 3),
  (1741, 1, 4), (1601, 1, 12), (1741, 1, 5), (1601, 4, 12), (1747, 1, 1),
  (1747, 1, 3), (1747, 1, 4), (1607, 1, 12), (1747, 1, 5), (1609, 1, 12)
]

private theorem check1 :
    ∀ i : Fin 75, checkTriple (1605 + i.1) (witnesses1.getD i.1 (0, 0, 0)) = true := by
  decide +kernel

private theorem check2 :
    ∀ i : Fin 75, checkTriple (1680 + i.1) (witnesses2.getD i.1 (0, 0, 0)) = true := by
  decide +kernel

theorem main : OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _h4 _h1004
  by_cases hmid : n < 1680
  · have h := check1 ⟨n - 1605, by omega⟩
    have hn : 1605 + (n - 1605) = n := by omega
    rw [hn] at h
    exact of_checkTriple h
  · have h := check2 ⟨n - 1680, by omega⟩
    have hn : 1680 + (n - 1680) = n := by omega
    rw [hn] at h
    exact of_checkTriple h

end OMA.Proof_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Proof_oeis_a144559_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1.main

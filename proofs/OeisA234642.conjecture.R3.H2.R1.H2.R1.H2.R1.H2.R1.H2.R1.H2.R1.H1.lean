import OMAReductions.R_OeisA234642_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `OeisA234642.conjecture.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

Verifies that every natural number `m` with `1015 < m ≤ 1165` and `m % 4 = 3`
admits a representation `p ^ a * q ^ b * (p + q - 1) = m` for primes `5 ≤ p < q`
and natural numbers `a, b`. All 37 cases (`m = 1019 + 4 * i`, `i < 37`) are
verified in a single kernel-decidable table check using trial division up to 33.
-/

namespace OMA.OeisA234642_R3_H2_R1x6_H1

private def isOddPrime35 (n : ℕ) : Bool :=
  5 ≤ n && n < 1225 && n % 2 == 1 &&
  (List.finRange 16).all fun j =>
    let d := 2 * j.val + 3
    n == d || n % d != 0

private theorem prime_of_isOddPrime35 {n : ℕ} (h : isOddPrime35 n = true) : n.Prime := by
  simp only [isOddPrime35, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_finRange, Bool.or_eq_true, bne_iff_ne, ne_eq,
    forall_const] at h
  rcases h with ⟨⟨⟨hge, hlt⟩, hodd⟩, hdiv⟩
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hne2 : n.minFac ≠ 2 := by
    intro h2
    have hd : 2 ∣ n := h2 ▸ Nat.minFac_dvd n
    omega
  have hm_odd : n.minFac % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h2 | ho
    · exact absurd h2 hne2
    · exact ho
  have hm_ge3 : 3 ≤ n.minFac := by
    have := hmp.two_le
    omega
  have hm_lt35 : n.minFac < 35 := by nlinarith
  let j : Fin 16 := ⟨(n.minFac - 3) / 2, by omega⟩
  have hdj : 2 * j.val + 3 = n.minFac := by
    dsimp [j]
    omega
  have hmod0 : n % n.minFac = 0 := Nat.dvd_iff_mod_eq_zero.mp (Nat.minFac_dvd n)
  rcases hdiv j with heq | hne
  · rw [hdj] at heq
    exact hnp (heq ▸ hmp)
  · rw [hdj] at hne
    exact hne hmod0

private def witnesses : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (7, 1013, 0, 0), (5, 1019, 0, 0), (7, 1021, 0, 0), (11, 1021, 0, 0),
  (5, 1031, 0, 0), (7, 1033, 0, 0), (5, 1039, 0, 0), (17, 1031, 0, 0),
  (13, 1039, 0, 0), (5, 1051, 0, 0), (11, 1049, 0, 0), (13, 1051, 0, 0),
  (5, 1063, 0, 0), (11, 1061, 0, 0), (5, 211, 1, 0), (11, 1069, 0, 0),
  (23, 1061, 0, 0), (19, 1069, 0, 0), (5, 1087, 0, 0), (5, 1091, 0, 0),
  (7, 151, 1, 0), (7, 1097, 0, 0), (5, 1103, 0, 0), (19, 1093, 0, 0),
  (7, 1109, 0, 0), (11, 1109, 0, 0), (7, 1117, 0, 0), (5, 1123, 0, 0),
  (11, 29, 0, 1), (5, 223, 1, 0), (11, 1129, 0, 0), (41, 1103, 0, 0),
  (7, 31, 0, 1), (23, 1129, 0, 0), (5, 227, 1, 0), (7, 1153, 0, 0),
  (11, 1153, 0, 0)
]

private def checkEntry (i : Fin 37) : Bool :=
  let (p, q, a, b) := witnesses.getD i.val (0, 0, 0, 0)
  5 ≤ p && p < q && isOddPrime35 p && isOddPrime35 q &&
  p ^ a * q ^ b * (p + q - 1) == 1019 + 4 * i.val

private theorem all_valid : ∀ i : Fin 37, checkEntry i = true := by
  decide +kernel

theorem proof_H1 :
    OMA.R_OeisA234642_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hmod
  let i : Fin 37 := ⟨(m - 1019) / 4, by omega⟩
  have hm : 1019 + 4 * i.val = m := by
    dsimp [i]
    omega
  have hchk := all_valid i
  unfold checkEntry at hchk
  rcases hget : witnesses.getD i.val (0, 0, 0, 0) with ⟨p, q, a, b⟩
  rw [hget] at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hp5, hpq⟩, hpp⟩, hqp⟩, heq⟩
  exact ⟨p, q, a, b, hp5, hpq, prime_of_isOddPrime35 hpp, prime_of_isOddPrime35 hqp, heq.trans hm⟩

end OMA.OeisA234642_R3_H2_R1x6_H1

theorem OMA.solution :
    OMA.R_OeisA234642_conjecture_R3_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.OeisA234642_R3_H2_R1x6_H1.proof_H1

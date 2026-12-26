import OMAReductions.R_OeisA234642_conjecture_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `OeisA234642.conjecture.R3.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
for every `m ∈ (1015, 1165]` with `m % 4 = 1`, there exist primes `5 ≤ p < q` and
natural numbers `a, b` such that `p ^ a * q ^ b * (p + q - 1) = m`.
-/

namespace OMA.Proof_A234642_H1

private def isOddPrime35 (n : ℕ) : Bool :=
  5 ≤ n && n < 1225 && n % 2 == 1 &&
    (List.range 16).all fun j => n == 2 * j + 3 || n % (2 * j + 3) != 0

private theorem isOddPrime35_prime (n : ℕ) (h : isOddPrime35 n = true) : n.Prime := by
  simp only [isOddPrime35, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨hn5, hnlt⟩, hnodd⟩, hdiv⟩
  by_contra hnp
  have hd_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hd_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hd_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hd_lt : n.minFac < 35 := by nlinarith
  have hd_ge2 : 2 ≤ n.minFac := hd_prime.two_le
  have hd_odd : n.minFac % 2 = 1 := by
    by_contra heven
    have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero (by omega)
    have h2n : 2 ∣ n := dvd_trans h2dvd hd_dvd
    omega
  have hj : (n.minFac - 3) / 2 < 16 := by omega
  have hdj : 2 * ((n.minFac - 3) / 2) + 3 = n.minFac := by omega
  rcases hdiv ((n.minFac - 3) / 2) hj with heq | hne
  · rw [hdj] at heq
    exact hnp (heq ▸ hd_prime)
  · rw [hdj] at hne
    exact hne (Nat.mod_eq_zero_of_dvd hd_dvd)

private def witnesses : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (5, 1013, 0, 0),
  (13, 1009, 0, 0),
  (5, 37, 2, 0),
  (11, 1019, 0, 0),
  (13, 1021, 0, 0),
  (5, 1033, 0, 0),
  (11, 1031, 0, 0),
  (7, 1039, 0, 0),
  (11, 1039, 0, 0),
  (5, 1049, 0, 0),
  (7, 1051, 0, 0),
  (11, 1051, 0, 0),
  (5, 1061, 0, 0),
  (7, 1063, 0, 0),
  (5, 1069, 0, 0),
  (17, 1061, 0, 0),
  (13, 1069, 0, 0),
  (5, 31, 0, 1),
  (11, 89, 1, 0),
  (7, 1087, 0, 0),
  (5, 1093, 0, 0),
  (5, 1097, 0, 0),
  (5, 13, 1, 1),
  (7, 1103, 0, 0),
  (5, 1109, 0, 0),
  (31, 1087, 0, 0),
  (5, 1117, 0, 0),
  (5, 41, 2, 0),
  (7, 1123, 0, 0),
  (5, 1129, 0, 0),
  (29, 1109, 0, 0),
  (7, 157, 1, 0),
  (17, 1129, 0, 0),
  (41, 1109, 0, 0),
  (31, 1123, 0, 0),
  (5, 1153, 0, 0),
  (11, 1151, 0, 0),
  (5, 229, 1, 0)
]

private def checkWitness (i : ℕ) (w : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (p, q, a, b) := w
  5 ≤ p && p < q && isOddPrime35 p && isOddPrime35 q &&
    p ^ a * q ^ b * (p + q - 1) == 1017 + 4 * i

private theorem checkAll_true :
    ∀ i : Fin 38, checkWitness i.val witnesses[i.val]! = true := by
  decide +kernel

end OMA.Proof_A234642_H1

theorem OMA.solution :
    OMA.R_OeisA234642_conjecture_R3_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hmod
  have hi : (m - 1017) / 4 < 38 := by omega
  have hm : 1017 + 4 * ((m - 1017) / 4) = m := by omega
  let i : Fin 38 := ⟨(m - 1017) / 4, hi⟩
  have hcheck := OMA.Proof_A234642_H1.checkAll_true i
  rcases h : OMA.Proof_A234642_H1.witnesses[i.val]! with ⟨p, q, a, b⟩
  rw [h] at hcheck
  simp only [OMA.Proof_A234642_H1.checkWitness, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hp5, hpq⟩, hpp⟩, hqp⟩, heq⟩
  exact ⟨p, q, a, b, hp5, hpq,
    OMA.Proof_A234642_H1.isOddPrime35_prime p hpp,
    OMA.Proof_A234642_H1.isOddPrime35_prime q hqp,
    by rw [heq, hm]⟩

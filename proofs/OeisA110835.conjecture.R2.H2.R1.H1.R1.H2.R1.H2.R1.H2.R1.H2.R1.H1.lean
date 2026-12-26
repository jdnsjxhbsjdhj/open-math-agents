import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Proof of `OeisA110835.conjecture.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`:
for every natural number `x` with `950 < x` and `x ≤ 1100`, there exists a prime `p`
satisfying `x < p` and `p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt`.
-/

namespace OMA.OeisA110835R2H2R1H1R1H2R1H2R1H2R1H2R1H1

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | d + 1 => (n % d != 0) && noDivBelow n d

private lemma noDivBelow_spec {n k d : ℕ} (h : noDivBelow n k = true)
    (hd2 : 2 ≤ d) (hdk : d < k) : ¬ d ∣ n := by
  induction k with
  | zero => omega
  | succ m ih =>
    match m with
    | 0 => omega
    | 1 => omega
    | m' + 2 =>
      simp only [noDivBelow, Bool.and_eq_true, bne_iff_ne, ne_eq,
        ← Nat.dvd_iff_mod_eq_zero] at h
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hdk) with hlt | rfl
      · exact ih h.2 hlt
      · exact h.1

private lemma prime_of_noDivBelow {n : ℕ} (h2 : 2 ≤ n) (hlt : n < 34 * 34)
    (hnd : noDivBelow n 34 = true) : n.Prime := by
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf2 : 2 ≤ n.minFac := Nat.Prime.two_le (Nat.minFac_prime (by omega))
  have hmf34 : n.minFac < 34 := by nlinarith
  exact noDivBelow_spec hnd hmf2 hmf34 (Nat.minFac_dvd n)

private def witnesses : List ℕ :=
  [ 953, 953, 967, 967, 967, 967, 967, 967, 967, 967,
    967, 967, 967, 967, 967, 967, 971, 971, 971, 971,
    977, 977, 977, 977, 977, 977, 983, 983, 983, 983,
    983, 983, 991, 991, 991, 991, 991, 991, 991, 991,
    997, 997, 997, 997, 997, 997, 1009, 1009, 1009, 1009,
    1009, 1009, 1009, 1009, 1009, 1009, 1009, 1009, 1013, 1013,
    1013, 1013, 1019, 1019, 1019, 1019, 1019, 1019, 1021, 1021,
    1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031, 1031,
    1033, 1033, 1039, 1039, 1039, 1039, 1039, 1039, 1049, 1049,
    1049, 1049, 1049, 1049, 1049, 1049, 1049, 1049, 1051, 1051,
    1061, 1061, 1061, 1061, 1061, 1061, 1061, 1061, 1061, 1061,
    1063, 1063, 1069, 1069, 1069, 1069, 1069, 1069, 1087, 1087,
    1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087, 1087,
    1087, 1087, 1087, 1087, 1087, 1087, 1091, 1091, 1091, 1091,
    1093, 1093, 1097, 1097, 1097, 1097, 1103, 1103, 1103, 1103 ]

private def checkItem (i : ℕ) : Bool :=
  let x := 951 + i
  let p := witnesses.getD i 0
  decide (2 ≤ p) && decide (p < 34 * 34) && noDivBelow p 34 &&
    decide (x < p) && decide (p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt)

private lemma checkAll : (List.range 150).all checkItem = true := by
  decide +kernel

private theorem main :
    OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hlo hhi
  have hi : x - 951 ∈ List.range 150 := List.mem_range.mpr (by omega)
  have h := List.all_eq_true.mp checkAll (x - 951) hi
  have hx : 951 + (x - 951) = x := by omega
  simp only [checkItem, hx, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨witnesses.getD (x - 951) 0,
    prime_of_noDivBelow h.1.1.1.1 h.1.1.1.2 h.1.1.2, h.1.2, h.2⟩

end OMA.OeisA110835R2H2R1H1R1H2R1H2R1H2R1H2R1H1

theorem OMA.solution :
    OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.OeisA110835R2H2R1H1R1H2R1H2R1H2R1H2R1H1.main

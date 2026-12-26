import OMAReductions.R_mo_331984_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `mo-331984.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`

Verifies Goldbach's conjecture for all even integers `s` with `950 < s ≤ 1100`
(`s = 952, 954, ..., 1100`) using an explicit witness list of 75 odd primes `p`
such that both `p` and `s - p` are odd primes below `34^2 = 1156`, certified via
trial division by odd integers `3, 5, ..., 33` and `Nat.minFac_sq_le_self`.
-/

private def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => (decide (n = 2 * j + 3) || decide (n % (2 * j + 3) ≠ 0)) && noDivOdd n j

private def isOddPrime34 (n : ℕ) : Bool :=
  decide (2 < n) && decide (n < 1156) && decide (n % 2 ≠ 0) && noDivOdd n 16

private theorem noDivOdd_spec {n k : ℕ} (h : noDivOdd n k = true) :
    ∀ j < k, n = 2 * j + 3 ∨ n % (2 * j + 3) ≠ 0 := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [noDivOdd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private theorem isOddPrime34_prime {n : ℕ} (h : isOddPrime34 n = true) : n.Prime := by
  simp only [isOddPrime34, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hgt2, hlt⟩, hodd⟩, hnodiv⟩
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd := Nat.minFac_dvd n
  have hmp : (Nat.minFac n).Prime := Nat.minFac_prime (by omega)
  have hm_ge2 : 2 ≤ Nat.minFac n := hmp.two_le
  have hm_ne2 : Nat.minFac n ≠ 2 := by
    intro h2
    rw [h2] at hdvd
    have := Nat.mod_eq_zero_of_dvd hdvd
    omega
  have hm_odd : Nat.minFac n % 2 = 1 := by
    rcases hmp.eq_two_or_odd with h2 | hodd_m
    · exact absurd h2 hm_ne2
    · exact hodd_m
  have hm_lt34 : Nat.minFac n < 34 := by nlinarith
  have hj_lt : (Nat.minFac n - 3) / 2 < 16 := by omega
  have hj_eq : 2 * ((Nat.minFac n - 3) / 2) + 3 = Nat.minFac n := by omega
  have hcase := noDivOdd_spec hnodiv ((Nat.minFac n - 3) / 2) hj_lt
  rw [hj_eq] at hcase
  rcases hcase with hEq | hMod
  · exact hnp (hEq ▸ hmp)
  · exact hMod (Nat.mod_eq_zero_of_dvd hdvd)

private def witnesses : List ℕ :=
  [5, 7, 3, 5, 7, 43, 11, 13, 31, 3, 5, 3, 5, 7, 3, 5, 7, 3, 5, 7,
   73, 3, 5, 7, 3, 5, 7, 23, 11, 13, 3, 5, 3, 5, 7, 3, 3, 5, 7, 11,
   11, 3, 3, 5, 7, 3, 5, 7, 17, 11, 3, 3, 5, 7, 11, 11, 3, 3, 5, 7,
   3, 5, 7, 17, 11, 13, 23, 17, 19, 3, 5, 3, 3, 5, 3]

private def checkAll : ℕ → List ℕ → Bool
  | _, [] => true
  | s, p :: ps =>
    decide (p ≤ s) && isOddPrime34 p && isOddPrime34 (s - p) && checkAll (s + 2) ps

private theorem checkAll_ok : checkAll 952 witnesses = true ∧ witnesses.length = 75 := by
  decide +kernel

private theorem checkAll_spec {s : ℕ} {ps : List ℕ} (h : checkAll s ps = true) :
    ∀ i < ps.length, ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ s + 2 * i = p + q := by
  induction ps generalizing s with
  | nil => intro i hi; simp at hi
  | cons p ps ih =>
    simp only [checkAll, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero =>
      refine ⟨p, s - p, isOddPrime34_prime h.1.1.2, isOddPrime34_prime h.1.2, ?_⟩
      omega
    | succ i =>
      have hi' : i < ps.length := by simpa using hi
      have ⟨p', q', hp', hq', heq⟩ := ih h.2 i hi'
      refine ⟨p', q', hp', hq', ?_⟩
      omega

theorem OMA.solution : OMA.R_mo_331984_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro s hlo hhi heven
  rcases heven with ⟨k, hk⟩
  have hi_lt : (s - 952) / 2 < witnesses.length := by
    rw [checkAll_ok.2]
    omega
  have ⟨p, q, hp, hq, heq⟩ := checkAll_spec checkAll_ok.1 ((s - 952) / 2) hi_lt
  refine ⟨p, q, hp, hq, ?_⟩
  omega

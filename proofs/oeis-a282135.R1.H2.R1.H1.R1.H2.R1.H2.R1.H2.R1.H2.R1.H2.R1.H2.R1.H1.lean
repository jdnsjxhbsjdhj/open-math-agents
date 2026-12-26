import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

private def aWitnesses : Array ℕ := #[
  2, 1, 1, 1, 1, 2, 3, 5, 1, 1, 2, 3, 5, 5, 1, 2, 3, 10, 5, 6,
  7, 13, 21, 10, 1, 2, 3, 25, 1, 2, 3, 1, 2, 3, 7, 5, 1, 2, 3, 12,
  5, 1, 2, 1, 1, 2, 1, 2, 3, 1, 2, 3, 7, 5, 6, 7, 11, 12, 1, 1,
  2, 3, 5, 5, 1, 2, 1, 2, 3, 1, 2, 3, 1, 2, 3, 7, 1, 2, 3, 1,
  2, 1, 2, 1, 2, 3, 6, 1, 1, 2, 3, 5, 1, 1, 1, 2, 3, 5, 5, 1,
  2, 1, 1, 2, 3, 5, 5, 1, 2, 1, 2, 1, 1, 1, 2, 3, 1, 2, 1, 1,
  2, 3, 5, 1, 2, 3, 11, 5, 6, 1, 2, 3, 10, 1, 1, 2, 1, 1, 2, 3,
  5, 1, 2, 3, 11, 5, 6, 1, 1, 2
]

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | d + 3 => (decide (n ≤ d + 2) || (n % (d + 2) != 0)) && noDivBelow n (d + 2)

private lemma noDivBelow_sound (n : ℕ) :
    ∀ m, noDivBelow n m = true → ∀ d, 2 ≤ d → d < m → d < n → ¬ (d ∣ n)
  | 0, _, _, _, _, _ => by omega
  | 1, _, _, _, _, _ => by omega
  | 2, _, _, _, _, _ => by omega
  | m + 3, h, d, hd1, hd2, hdn => by
    simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
      bne_iff_ne, ne_eq] at h
    by_cases hdm : d = m + 2
    · subst hdm
      rcases h.1 with hle | hmod
      · omega
      · intro hdvd
        exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
    · exact noDivBelow_sound n (m + 2) h.2 d hd1 (by omega) hdn

private lemma prime_of_noDivBelow {n : ℕ} (hn2 : 2 ≤ n) (hn_lt : n < 85 * 85)
    (hnd : noDivBelow n 85 = true) : n.Prime := by
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hmf_ge : 2 ≤ n.minFac := (Nat.minFac_prime hne1).two_le
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : n.minFac < 85 := by nlinarith
  have hmf_ltn : n.minFac < n := by nlinarith
  exact noDivBelow_sound n 85 hnd n.minFac hmf_ge hmf_lt hmf_ltn (Nat.minFac_dvd n)

private def checkOne (i : ℕ) : Bool :=
  let k := 1052 + i
  let a := aWitnesses.getD i 0
  let b := k - 1 - a
  let p := 6 * a + 1
  let q := 6 * b + 5
  (a + 1 ≤ k) &&
  (2 ≤ p) && (p < 85 * 85) && noDivBelow p 85 &&
  (2 ≤ q) && (q < 85 * 85) && noDivBelow q 85

private def checkAll : ℕ → Bool
  | 0 => true
  | n + 1 => checkOne n && checkAll n

private lemma checkAll_sound : ∀ n, checkAll n = true → ∀ i, i < n → checkOne i = true
  | 0, _, _, hi => by omega
  | n + 1, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    by_cases hin : i = n
    · subst hin; exact h.1
    · exact checkAll_sound n h.2 i (by omega)

private lemma checkAll_150 : checkAll 150 = true := by decide +kernel

theorem OMA.solution :
    OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k hk1 hk2
  have hi : k - 1052 < 150 := by omega
  have hcheck : checkOne (k - 1052) = true := checkAll_sound 150 checkAll_150 (k - 1052) hi
  simp only [checkOne, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hcheck
  have hk_eq : 1052 + (k - 1052) = k := by omega
  rw [hk_eq] at hcheck
  rcases hcheck with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ⟨aWitnesses.getD (k - 1052) 0, k - 1 - aWitnesses.getD (k - 1052) 0,
    prime_of_noDivBelow h2 h3 h4, prime_of_noDivBelow h5 h6 h7, by omega⟩

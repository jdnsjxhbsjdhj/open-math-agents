import OMAReductions.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1
import Mathlib

namespace OMA_a282135_H1

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 => true
  | 1 => true
  | 2 => true
  | d + 1 => (n % d != 0 || decide (d ≥ n)) && noDivBelow n d

private lemma noDivBelow_spec (n m : ℕ) (h : noDivBelow n m = true) :
    ∀ d, 2 ≤ d → d < m → d < n → n % d ≠ 0 := by
  induction m with
  | zero => intro d _ hd; omega
  | succ m ih =>
    cases m with
    | zero => intro d _ hd; omega
    | succ m =>
      cases m with
      | zero => intro d hd1 hd2; omega
      | succ m =>
        simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
          decide_eq_true_eq] at h
        intro d hd1 hd2 hdn
        by_cases hdm : d = m + 2
        · subst hdm
          rcases h.1 with hmod | hge
          · exact hmod
          · omega
        · exact ih h.2 d hd1 (by omega) hdn

private def isPrimeLt3025 (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivBelow n 55

private lemma prime_of_isPrimeLt3025 (n : ℕ) (hn : n < 3025) (h : isPrimeLt3025 n = true) :
    n.Prime := by
  simp only [isPrimeLt3025, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_ge2 : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt55 : n.minFac < 55 := by nlinarith
  have hmf_le : n.minFac ≤ n := Nat.minFac_le (by omega)
  have hmf_ne : n.minFac ≠ n := by
    intro heq
    rw [heq] at hmf_prime
    exact hnp hmf_prime
  have hmod : n % n.minFac ≠ 0 := noDivBelow_spec n 55 h.2 n.minFac hmf_ge2 hmf_lt55 (by omega)
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)

private def witnesses : Array ℕ := #[
  2, 3, 0, 0, 0, 1, 2, 3, 4, 0, 1, 2, 0, 0, 0, 1, 0, 0, 1, 0,
  1, 2, 3, 4, 7, 6, 0, 0, 0, 1, 2, 3, 4, 6, 0, 1, 2, 0, 0, 0,
  1, 0, 1, 2, 3, 4, 0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 3, 4, 0, 0,
  1, 0, 1, 0, 1, 2, 0, 0, 0, 0, 1, 2, 0, 1, 2, 3, 4, 0, 1, 2,
  3, 4, 0, 1, 0, 1, 0, 1, 0, 1, 2, 3, 4, 7, 6, 7, 8, 0, 1, 2,
  3, 0, 1, 0, 1, 2, 3, 0, 1, 2, 3, 0, 0, 1, 0, 1, 0, 0, 0, 1,
  2, 0, 1, 2, 0, 1, 2, 3, 0, 0, 1, 2, 0, 0, 1, 2, 3, 0, 1, 0,
  1, 2, 3, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1,
  2, 3, 4, 7, 6, 7, 8, 0, 0, 1, 2, 3, 0, 0, 1, 2, 3, 0, 0, 1,
  2, 3, 0, 1, 0, 1, 2, 3, 0, 0, 1, 0, 0, 1, 2, 3, 0, 1, 0, 0,
  1, 0, 0, 0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 1, 2, 3, 4, 8, 6, 7,
  8, 0, 1, 0, 0, 1, 2, 3, 4, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1,
  2, 3, 0, 0, 1, 2, 3, 0, 0, 0, 1, 0, 1, 2, 0, 1, 0, 1, 0, 1,
  2, 3, 0, 1, 0, 1, 0, 1, 2, 0, 1, 2, 0, 0, 1, 2, 0, 1, 2, 0,
  1, 2, 0, 0, 0, 1, 2, 0, 1, 0, 1, 2, 0, 0, 0, 1, 2, 3, 4, 0
]

private def checkIdx (i : ℕ) : Bool :=
  let k := 201 + i
  let a := witnesses.getD i 0
  let b := k - 1 - a
  decide (a < b) && decide (a + b + 1 = k) &&
    isPrimeLt3025 (6 * a + 5) && isPrimeLt3025 (6 * b + 5)

private def checkAll : ℕ → Bool
  | 0 => true
  | i + 1 => checkIdx i && checkAll i

private lemma checkAll_spec (n : ℕ) (h : checkAll n = true) :
    ∀ i < n, checkIdx i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi
    by_cases hin : i = n
    · subst hin; exact h.1
    · exact ih h.2 i (by omega)

private lemma checkAll_300 : checkAll 300 = true := by decide +kernel

end OMA_a282135_H1

theorem OMA.solution : OMA.R_oeis_a282135_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro k hk1 hk2 _ _
  have hi : k - 201 < 300 := by omega
  have hchk := OMA_a282135_H1.checkAll_spec 300 OMA_a282135_H1.checkAll_300 (k - 201) hi
  simp only [OMA_a282135_H1.checkIdx, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hk_eq : 201 + (k - 201) = k := by omega
  rw [hk_eq] at hchk
  set a := OMA_a282135_H1.witnesses.getD (k - 201) 0
  set b := k - 1 - a
  refine ⟨a, b, ?_, ?_, hchk.1.1.1, hchk.1.1.2⟩
  · exact OMA_a282135_H1.prime_of_isPrimeLt3025 _ (by omega) hchk.1.2
  · exact OMA_a282135_H1.prime_of_isPrimeLt3025 _ (by omega) hchk.2

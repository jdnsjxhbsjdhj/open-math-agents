import OMAReductions.R_oeis_a100952_R1_H2_R1
import Mathlib

open OMA.S_oeis_a100952

private lemma all_ok :
    ∀ n ∈ List.range 301, 1 ≤ n → n ∉ knownTerms →
      ∀ p ∈ ([2, 3, 5] : List ℕ), ¬ p ∣ n →
        (∀ a ∈ ([2, 3] : List ℕ), a < p → a ∣ n) →
        n % (p + 1) = 0 → p * p ≤ n →
        (n - p * p).Prime → (n / (p + 1)).Prime →
        ∃ q ∈ List.range 301, q.Prime ∧ (n - p * q).Prime ∧
          q ≠ p ∧ q ≠ n / (p + 1) ∧ p * q ≤ n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a100952_R1_H2_R1.H1 := by
  intro n p hn_le hn_ge hn_not hp hp5 hndvd hsmall s t hs ht hns hnt
  have hp_mem : p ∈ ([2, 3, 5] : List ℕ) := by
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · simp
    · simp
    · exfalso; exact (by decide : ¬ Nat.Prime 4) hp
    · simp
  have hsmall' : ∀ a ∈ ([2, 3] : List ℕ), a < p → a ∣ n := by
    intro a ha hap
    have ha_prime : a.Prime := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> norm_num
    exact hsmall a ha_prime hap
  have hmod : n % (p + 1) = 0 := by
    rw [hnt]
    exact Nat.mul_mod_right (p + 1) t
  have hdiv : n / (p + 1) = t := by
    rw [hnt]
    exact Nat.mul_div_cancel_left t (by omega)
  have hsub : n - p * p = s := by omega
  have hres := all_ok n (List.mem_range.mpr (by omega)) hn_ge hn_not p hp_mem hndvd hsmall'
    hmod (by omega) (by rwa [hsub]) (by rwa [hdiv])
  rcases hres with ⟨q, _, hq, hr, hqp, hqt, hpq⟩
  rw [hdiv] at hqt
  exact ⟨q, n - p * q, hq, hr, hqp, hqt, by omega⟩

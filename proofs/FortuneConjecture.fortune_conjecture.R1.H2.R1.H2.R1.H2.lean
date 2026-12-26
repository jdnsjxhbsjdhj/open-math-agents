import OMAReductions.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Primorial

-- Step FortuneConjecture.fortune_conjecture.R1.H2.R1.H2.R1.H2:
-- (p_{n+1})^4 ≤ 16 * primorial (p_n) for all n ≥ 4.
-- Credit: @ordinarybob

/-!
# Upper bound `(p_{n+1})^4 ≤ 16 * primorial (p_n)` for `n ≥ 4`

We compute the first eight primes `p_0 = 2, …, p_7 = 19`, verify the inequality directly for
`n = 4, 5, 6`, and induct for `n ≥ 6` using Bertrand's postulate `p_{n+2} ≤ 2 * p_{n+1}` together
with `16 ≤ p_{n+1}` and `p_{n+1} * primorial (p_n) ≤ primorial (p_{n+1})`.
-/

namespace OMA.P_Fortune_PrimorialBound

open Nat Finset

private lemma nth_prime_prime (k : ℕ) : (Nat.nth Nat.Prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k

private lemma nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma nth_prime_succ_le_of_prime {k q : ℕ} (hq : q.Prime)
    (hlt : Nat.nth Nat.Prime k < q) : Nat.nth Nat.Prime (k + 1) ≤ q := by
  have hj : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q :=
    Nat.nth_count hq
  have hkj : k < Nat.count Nat.Prime q := by
    by_contra hle
    push Not at hle
    have := nth_prime_strictMono.monotone hle
    rw [hj] at this
    omega
  have hle : k + 1 ≤ Nat.count Nat.Prime q := hkj
  calc Nat.nth Nat.Prime (k + 1)
      ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := nth_prime_strictMono.monotone hle
    _ = q := hj

private lemma nth_prime_succ_eq {k a b : ℕ}
    (ha : Nat.nth Nat.Prime k = a) (hb : b.Prime) (hlt : a < b)
    (hnone : ∀ m, a < m → m < b → ¬ m.Prime) :
    Nat.nth Nat.Prime (k + 1) = b := by
  have hle : Nat.nth Nat.Prime (k + 1) ≤ b :=
    nth_prime_succ_le_of_prime hb (ha ▸ hlt)
  have hgt : a < Nat.nth Nat.Prime (k + 1) := by
    rw [← ha]
    exact nth_prime_strictMono (Nat.lt_succ_self k)
  by_contra hne
  have hlt' : Nat.nth Nat.Prime (k + 1) < b := lt_of_le_of_ne hle hne
  exact hnone (Nat.nth Nat.Prime (k + 1)) hgt hlt' (nth_prime_prime (k + 1))

private lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have h3 : Nat.nth Nat.Prime 3 = 7 := Nat.nth_prime_three_eq_seven
  refine nth_prime_succ_eq h3 (by decide) (by decide) fun m h1 h2 => ?_
  interval_cases m <;> decide

private lemma nth_prime_five : Nat.nth Nat.Prime 5 = 13 := by
  refine nth_prime_succ_eq nth_prime_four (by decide) (by decide) fun m h1 h2 => ?_
  interval_cases m
  decide

private lemma nth_prime_six : Nat.nth Nat.Prime 6 = 17 := by
  refine nth_prime_succ_eq nth_prime_five (by decide) (by decide) fun m h1 h2 => ?_
  interval_cases m <;> decide

private lemma nth_prime_seven : Nat.nth Nat.Prime 7 = 19 := by
  refine nth_prime_succ_eq nth_prime_six (by decide) (by decide) fun m h1 h2 => ?_
  interval_cases m
  decide

private lemma nth_prime_succ_le_two_mul (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) ≤ 2 * Nat.nth Nat.Prime k := by
  have hne : Nat.nth Nat.Prime k ≠ 0 := (nth_prime_prime k).ne_zero
  obtain ⟨q, hq, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (Nat.nth Nat.Prime k) hne
  exact le_trans (nth_prime_succ_le_of_prime hq hlt) hle

private lemma mul_primorial_le_primorial_succ (k : ℕ) :
    Nat.nth Nat.Prime (k + 1) * primorial (Nat.nth Nat.Prime k) ≤
      primorial (Nat.nth Nat.Prime (k + 1)) := by
  set a := Nat.nth Nat.Prime k
  set b := Nat.nth Nat.Prime (k + 1)
  have hab : a < b := nth_prime_strictMono (Nat.lt_succ_self k)
  have hb : b.Prime := nth_prime_prime (k + 1)
  let Sa := (Finset.range (a + 1)).filter Nat.Prime
  let Sb := (Finset.range (b + 1)).filter Nat.Prime
  have hbMem : b ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hb⟩
  have hsub : Sa ⊆ Sb.erase b := by
    intro q hq
    rw [Finset.mem_erase]
    simp only [Sa, Sb, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact ⟨by omega, by omega, hq.2⟩
  have hprod_le : (∏ q ∈ Sa, q) ≤ ∏ q ∈ Sb.erase b, q := by
    refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => ?_
    have hq' := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).2
    exact hq'.one_le
  have hmul := Finset.mul_prod_erase Sb (fun q => q) hbMem
  change b * (∏ q ∈ Sa, q) ≤ ∏ q ∈ Sb, q
  rw [← hmul]
  exact Nat.mul_le_mul_left b hprod_le

private lemma bound_from_six : ∀ n : ℕ, 6 ≤ n →
    (Nat.nth Nat.Prime (n + 1)) ^ 4 ≤ 16 * primorial (Nat.nth Nat.Prime n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    rw [nth_prime_seven, nth_prime_six]
    decide
  | succ k hk ih =>
    have h16 : 16 ≤ Nat.nth Nat.Prime (k + 1) := by
      have h6 : 17 ≤ Nat.nth Nat.Prime k := by
        rw [← nth_prime_six]
        exact nth_prime_strictMono.monotone hk
      have hlt : Nat.nth Nat.Prime k < Nat.nth Nat.Prime (k + 1) :=
        nth_prime_strictMono (Nat.lt_succ_self k)
      omega
    have hbert : Nat.nth Nat.Prime (k + 2) ≤ 2 * Nat.nth Nat.Prime (k + 1) :=
      nth_prime_succ_le_two_mul (k + 1)
    calc (Nat.nth Nat.Prime (k + 2)) ^ 4
        ≤ (2 * Nat.nth Nat.Prime (k + 1)) ^ 4 := Nat.pow_le_pow_left hbert 4
      _ = 16 * (Nat.nth Nat.Prime (k + 1)) ^ 4 := by ring
      _ ≤ 16 * (16 * primorial (Nat.nth Nat.Prime k)) := Nat.mul_le_mul_left 16 ih
      _ ≤ 16 * (Nat.nth Nat.Prime (k + 1) * primorial (Nat.nth Nat.Prime k)) :=
          Nat.mul_le_mul_left 16 (Nat.mul_le_mul_right _ h16)
      _ ≤ 16 * primorial (Nat.nth Nat.Prime (k + 1)) :=
          Nat.mul_le_mul_left 16 (mul_primorial_le_primorial_succ k)

theorem main : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro n hn
  by_cases h6 : 6 ≤ n
  · exact bound_from_six n h6
  · have h45 : n = 4 ∨ n = 5 := by omega
    rcases h45 with rfl | rfl
    · rw [nth_prime_five, nth_prime_four]
      decide
    · rw [nth_prime_six, nth_prime_five]
      decide

end OMA.P_Fortune_PrimorialBound

theorem OMA.solution : OMA.R_FortuneConjecture_fortune_conjecture_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Fortune_PrimorialBound.main

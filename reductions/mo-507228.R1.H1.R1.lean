import OMAReductions.R_mo_507228_R1
import Mathlib

/-!
Extend the interval starting at the known least LCM sum by using descending
factorial radices in the spare summands. The remaining question begins at
the new cutoff. The parent reduction and its least-sum formula are due to
the contributors to R1, including project note 514696.
Credit: @sunidhiashtekar
-/

namespace OMA.R_mo_507228_R1_H1_R1

open OMA.S_mo_507228 Finset

def H1 : Prop := ∀ k d : ℕ, d < k.descFactorial (k - k.factorial.primeFactors.card) →
  sumWithLcm k (k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) + d)

def H2 : Prop := ∀ k : ℕ, 8 ≤ k → ∀ n : ℕ,
  k + (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) +
    k.descFactorial (k - k.factorial.primeFactors.card) ≤ n → sumWithLcm k n

theorem main : H1 → H2 → OMA.R_mo_507228_R1.H1 := by
  intro interval tail k hk
  let L := k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)
  let Q := k.descFactorial (k - k.factorial.primeFactors.card)
  change ∀ n : ℕ, L + 2 ^ min (k - k.factorial.primeFactors.card) (k.factorial.factorization 2) ≤ n → sumWithLcm k n
  intro n hn
  have hLn : L ≤ n := Nat.le_trans (Nat.le_add_right L _) hn
  have hsum : L + (n-L) = n := Nat.add_sub_of_le hLn
  by_cases large : L + Q ≤ n
  · exact tail k hk n large
  · have small : n-L < Q := by
      apply (Nat.add_lt_add_iff_left (k := L)).mp
      rw [hsum]
      exact Nat.lt_of_not_ge large
    have h := interval k (n-L) small
    change sumWithLcm k (L + (n-L)) at h
    simpa only [hsum] using h

end OMA.R_mo_507228_R1_H1_R1

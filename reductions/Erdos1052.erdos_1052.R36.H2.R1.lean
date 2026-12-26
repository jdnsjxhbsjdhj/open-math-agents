import OMAReductions.R_Erdos1052_erdos_1052_R36

/-! Split the valuation of the balanced product according to the residue of each odd prime power modulo four. -/
namespace OMA.R_Erdos1052_erdos_1052_R36_H2_R1

open Finset

/-- Local lifting at two. For odd exponents the alternating quotient is odd,
and an odd square is one modulo four. -/
def H1 : Prop :=
  ∀ p e : ℕ, p.Prime → 0 < e →
    (1 + p ^ e).factorization 2 =
      (if p ≠ 2 ∧ ¬ (p % 4 = 3 ∧ Odd e) then 1 else 0) +
      (if p % 4 = 3 ∧ Odd e then (1 + p).factorization 2 else 0)

/-- The number of ordinary components grows sublinearly in the exponent at two. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → ¬ IsSquare n →
    d * (n.primeFactors.filter fun p => p ≠ 2 ∧ ¬ (p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      padicValNat 2 n + C

/-- Control the total depth of the exceptional primes in the residue classes
-1 modulo powers of two by the number of ordinary components. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n → ¬ IsSquare n →
    (∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)), (1 + p).factorization 2) ≤
      K * ((n.primeFactors.filter fun p => p ≠ 2 ∧ ¬ (p % 4 = 3 ∧ Odd (n.factorization p))).card + 1)

lemma budget (h : H1) (n : ℕ) (hn : 0 < n)
    (hb : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) :
    1 + padicValNat 2 n =
      (n.primeFactors.filter fun p => p ≠ 2 ∧ ¬ (p % 4 = 3 ∧ Odd (n.factorization p))).card +
      (∑ p ∈ n.primeFactors.filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)), (1 + p).factorization 2) := by
  have htotal := congrArg (fun m : ℕ => m.factorization 2) hb
  rw [Nat.factorization_prod_apply (by intro p _; omega),
    Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_def n Nat.prime_two] at htotal
  rw [← htotal]
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  exact h p _ hp' (hp'.factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors hp))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R36.H2 := by
  rintro hlocal hs ⟨K, hk⟩
  obtain ⟨C, hc⟩ := hs (2 * (K + 1))
  refine ⟨C + 2 * K, ?_⟩
  intro n hn ha hb _ _ hns
  have he := budget hlocal n hn.2 hb
  have hw := hk n hn ha hns
  have ho := hc n hn ha hns
  nlinarith

end OMA.R_Erdos1052_erdos_1052_R36_H2_R1

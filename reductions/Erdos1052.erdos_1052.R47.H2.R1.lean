import OMAReductions.R_Erdos1052_erdos_1052_R47

namespace OMA.R_Erdos1052_erdos_1052_R47_H2_R1

open Finset

/-- A prime divisor of 2^a + 1 cannot be 7 modulo 8, since 2 would
be a square and -1 a nonsquare. Thus no power can be -1 modulo 8. -/
def H1 : Prop :=
  ∀ a p e : ℕ, p.Prime → p ∣ 1 + 2 ^ a →
    (1 + p ^ e).factorization 2 ≤ 2

/-- Bound the contribution from small primes and primes outside the
support of the factor supplied by 2. Allow half the exponent plus
a uniform additive error. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ padicValNat 2 n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ p ∈ n.primeFactors, 9 ∣ n.factorization p →
      ∃ r ∈ n.primeFactors, r % 18 = 1 ∧ 19 ≤ r ∧ r ∣ 1 + p ^ n.factorization p) →
    2 * (∑ p ∈ n.primeFactors.filter
      (fun p => ¬ (256 ≤ p ∧ p ∣ 1 + 2 ^ padicValNat 2 n)),
      (1 + p ^ n.factorization p).factorization 2) ≤ padicValNat 2 n + C

lemma count_large (a : ℕ) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 256 ≤ p ∧ p ∣ 1 + 2 ^ a) :
    8 * s.card ≤ a + 1 := by
  have sub : s ⊆ (1 + 2 ^ a : ℕ).primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hs p hp).1, (hs p hp).2.2, by positivity⟩
  apply (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (8 * s.card) = ∏ _p ∈ s, (256 : ℕ) := by rw [pow_mul, prod_const]; norm_num
    _ ≤ ∏ p ∈ s, p := prod_le_prod' fun p hp => (hs p hp).2.1
    _ ≤ 1 + 2 ^ a := Nat.le_of_dvd (by positivity)
      ((prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd _))
    _ ≤ 2 ^ (a + 1) := by
      rw [pow_succ]
      have : 0 < (2 : ℕ) ^ a := by positivity
      omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R47.H2 := by
  rintro hlocal ⟨C, hrest⟩
  refine ⟨2 * C, ?_⟩
  intro n hn ha hb hf
  specialize hrest n hn ha hb hf
  let a := padicValNat 2 n
  let P := fun p : ℕ => 256 ≤ p ∧ p ∣ 1 + 2 ^ a
  let s := n.primeFactors.filter P
  let f := fun p : ℕ => (1 + p ^ n.factorization p).factorization 2
  have hc := count_large a s (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have hl : ∑ p ∈ s, f p ≤ s.card * 2 := by
    calc
      _ ≤ ∑ _p ∈ s, (2 : ℕ) := sum_le_sum fun p hp =>
        hlocal a p _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)
          (mem_filter.mp hp).2.2
      _ = _ := by simp
  have ht : ∑ p ∈ n.primeFactors, f p = 1 + a := by
    have he := congrArg (fun m : ℕ => m.factorization 2) hb
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two] at he
    exact he
  rw [← sum_filter_add_sum_filter_not _ P] at ht
  change 2 * (∑ p ∈ n.primeFactors.filter (fun p => ¬ P p), f p) ≤ a + C at hrest
  change (∑ p ∈ s, f p) + _ = 1 + a at ht
  change a ≤ 2 * C
  omega

end OMA.R_Erdos1052_erdos_1052_R47_H2_R1

import OMAReductions.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1

namespace OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H1_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private def balance (k a m : ℕ) : Prop :=
  (2 ^ (a + 1) - 1) * σ 1 m = (k * 2 ^ a) * m

private def kernelPrimes (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => Odd (m.factorization p)

private def v (n : ℕ) : ℕ := n.factorization 2

/-- Bound the number of primes in the squarefree kernel of the odd part. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ r : ℕ, ∀ a m : ℕ, 0 < a → Odd m → balance k a m →
    (kernelPrimes m).card ≤ r

/-- Bound the depths of the congruences to -1 for a kernel prime and its exponent. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ b : ℕ, ∀ a m : ℕ, 0 < a → Odd m → balance k a m →
    ∀ p ∈ kernelPrimes m, v (p + 1) ≤ b ∧ v (m.factorization p + 1) ≤ b

/-- The local geometric sum formula from lifting the exponent at two. -/
def H3 : Prop :=
  ∀ p e : ℕ, p.Prime → Odd p →
    v (∑ i ∈ range (e + 1), p ^ i) =
      if Odd e then v (p + 1) + v (e + 1) - 1 else 0

theorem main : H1 → H2 → H3 → OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1.H1 := by
  intro countBound depthBound localFormula k hk
  obtain ⟨r, hr⟩ := countBound k hk
  obtain ⟨b, hb⟩ := depthBound k hk
  refine ⟨r * (b + b), ?_⟩
  intro a m ha hm h
  change balance k a m at h
  have hm0 : m ≠ 0 := fun he => hm.not_two_dvd_nat (by rw [he]; simp)
  have hd : 2 ^ a ∣ σ 1 m := by
    have ho : Odd ((2 : ℕ) ^ (a + 1) - 1) := by
      rw [Nat.odd_iff, pow_succ]
      have : 0 < (2 : ℕ) ^ a := by positivity
      omega
    have hc := Nat.prime_two.coprime_iff_not_dvd.mpr ho.not_two_dvd_nat
    apply (hc.pow_left a).dvd_of_dvd_mul_left
    rw [show _ = _ from h]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  let g (p : ℕ) := ∑ i ∈ range (m.factorization p + 1), p ^ i
  have hg (p : ℕ) (_hp : p ∈ m.primeFactors) : g p ≠ 0 := by
    apply ne_of_gt
    exact sum_pos' (fun i _ => Nat.zero_le _) ⟨0, by simp, by simp⟩
  have hs : σ 1 m = ∏ p ∈ m.primeFactors, g p := by
    simpa [g] using sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hm0
  rw [hs] at hd
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (prod_ne_zero_iff.mpr hg)).mp hd
  rw [Nat.factorization_prod_apply hg] at hle
  let w (p : ℕ) := v (p + 1) + v (m.factorization p + 1) - 1
  calc
    a ≤ ∑ p ∈ m.primeFactors, v (g p) := hle
    _ = ∑ p ∈ kernelPrimes m, w p := by
      unfold kernelPrimes
      rw [sum_filter]
      apply sum_congr rfl
      intro p hp
      have hop : Odd p := Nat.not_even_iff_odd.mp fun ht =>
        hm.not_two_dvd_nat (dvd_trans (even_iff_two_dvd.mp ht) (Nat.dvd_of_mem_primeFactors hp))
      exact localFormula p _ (Nat.prime_of_mem_primeFactors hp) hop
    _ ≤ ∑ _p ∈ kernelPrimes m, (b + b) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h₁, h₂⟩ := hb a m ha hm h p hp
      exact (Nat.sub_le _ _).trans (Nat.add_le_add h₁ h₂)
    _ ≤ r * (b + b) := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (hr a m ha hm h)

end OMA.R_Erdos1053_erdos_1053_variants_guy_R1_H1_R1_H1_R1

import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (EuclidNumbers.Euclid n).Composite →
    ∃ m : ℕ, n < m ∧ (EuclidNumbers.Euclid m).Composite

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_euclid_R2_H2_R1

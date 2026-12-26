import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2

/-!
Split H1 at B = 300.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ n : ℕ, B < n ∧
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial n

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ n : ℕ, B < n ∧
    ¬ ∃ q : ℕ, q.Prime ∧ (q + 2).Prime ∧ q + 1 = Nat.kthPrimorial n

theorem main : H1 → H2 → OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_composite_R2_H1_R1

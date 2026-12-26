import OMAReductions.R_Erdos694_erdos_694_variants_carmichael_R1

namespace OMA.R_Erdos694_erdos_694_variants_carmichael_R1_H2_R1

/-- Each prime costs a factor p - 1. The remaining budget can only
be spent on extra powers of primes already selected. -/
def H1 : Prop :=
  ∀ x : ℕ, 0 < x → 2 ∣ x →
    2 ∈ x.primeFactors ∧ (∀ p ∈ x.primeFactors, Nat.Prime p) ∧
    ∃ q : ℕ, Nat.totient x = q * (∏ p ∈ x.primeFactors, (p - 1)) ∧
      q.primeFactors ⊆ x.primeFactors

theorem extractSupport : H1 := by
  intro x hx he
  refine ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he, hx.ne'⟩,
    fun _ hp => Nat.prime_of_mem_primeFactors hp,
    x / (∏ p ∈ x.primeFactors, p), Nat.totient_eq_div_primeFactors_mul x, ?_⟩
  exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_dvd x)) hx.ne'

/-- Find a multiple of four whose budget admits at most one prime set.
For positive n only primes with p - 1 dividing n need be considered. -/
def H2 : Prop :=
  ∃ m : ℕ, 4 ≤ m ∧ 4 ∣ m ∧
    let admissible := fun (n : ℕ) (s : Finset ℕ) =>
      2 ∈ s ∧ (∀ p ∈ s, Nat.Prime p) ∧
        ∃ q : ℕ, n = q * (∏ p ∈ s, (p - 1)) ∧ q.primeFactors ⊆ s
    ∀ s t : Finset ℕ, admissible (Nat.totient m) s →
      admissible (Nat.totient m) t → s = t

theorem main : H1 → H2 → OMA.R_Erdos694_erdos_694_variants_carmichael_R1.H2 := by
  rintro extract ⟨m, hm, hd, unique⟩
  refine ⟨m, hm, hd, ?_⟩
  intro k hk _ hne heq
  have a := extract (2 * k) (by omega) (dvd_mul_right 2 k)
  rw [heq] at a
  have hs := unique _ _ a (extract m (by omega) (dvd_trans (by decide : 2 ∣ 4) hd))
  have eq := Nat.totient_mul_prod_primeFactors (2 * k)
  rw [heq, hs, Nat.totient_mul_prod_primeFactors] at eq
  have pos : 0 < ∏ p ∈ m.primeFactors, (p - 1) := by
    exact Finset.prod_pos fun p hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  exact hne (Nat.eq_of_mul_eq_mul_right pos eq.symm)

end OMA.R_Erdos694_erdos_694_variants_carmichael_R1_H2_R1

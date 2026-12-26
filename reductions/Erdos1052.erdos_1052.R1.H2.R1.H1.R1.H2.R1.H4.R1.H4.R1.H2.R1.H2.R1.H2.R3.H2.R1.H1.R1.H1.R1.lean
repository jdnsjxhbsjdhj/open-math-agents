import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1

/-!
In the residual case 2657 ∣ ν₂(n)/2, the binary component excludes both
2657² and 2657·3761 as divisors of ν₂(n)/2. Its cofactor therefore contains
neither residual prime. Cofactor one already gives the explicit bound 5314.
The balance identity and its modulus-three divisor obstruction are due to the
authors of the upstream 2657/3761 reduction (open-math-agents PR #171403).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

/-- The two composite binary indices are impossible for every member of the
four-prime single-repetition family with binary exponent 2 modulo 4. -/
def H1 : Prop := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    padicValNat 2 n % 4 = 2 →
    (¬ 2657 ^ 2 ∣ padicValNat 2 n / 2) ∧ (¬ 2657 * 3761 ∣ padicValNat 2 n / 2)

/-- The remaining bound for a proper cofactor containing neither residual prime. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    ∀ k : ℕ, padicValNat 2 n / 2 = 2657 * k →
    1 < k → ¬ 2657 ∣ k → ¬ 3761 ∣ k → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨A, bound⟩ := h2
  refine ⟨max A 5314, ?_⟩
  intro n hn z hz hzs hS he h20 h28 hm hd
  obtain ⟨k, hk⟩ := hd
  by_cases hlarge : 1 < k
  · obtain ⟨hsq, hmix⟩ := h1 n hn z hz hzs hS hm
    have h2657 : ¬ 2657 ∣ k := by
      intro h
      apply hsq
      rw [hk, sq]
      exact Nat.mul_dvd_mul_left 2657 h
    have h3761 : ¬ 3761 ∣ k := by
      intro h
      apply hmix
      rw [hk]
      exact Nat.mul_dvd_mul_left 2657 h
    exact (bound n hn z hz hzs hS he h20 h28 hm k hk hlarge h2657 h3761).trans
      (le_max_left _ _)
  · have hsmall : padicValNat 2 n ≤ 5314 := by omega
    exact hsmall.trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1_H1_R1_H1_R1

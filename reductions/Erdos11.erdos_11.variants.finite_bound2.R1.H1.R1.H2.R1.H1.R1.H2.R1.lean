import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 2 ^ 35 ≤ n → n < 2 ^ 40 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 2 ^ 35 ≤ n → n < 2 ^ 40 → 3 ∣ n →
    ∀ p : Fin 13 → ℕ, Function.Injective p →
      (∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1_H2_R1_H1_R1_H2_R1

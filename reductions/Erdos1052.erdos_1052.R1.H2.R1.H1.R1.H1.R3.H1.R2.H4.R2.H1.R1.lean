import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2

/-!
Split H1 at e = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_three_pow facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3 (simple_factorization_eq_one)

def H1 : Prop :=
  ∀ e : ℕ, e ≤ 300 → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = e →
    Odd e → (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19 ∨ 41 ≤ e) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      e % (2*d) ≠ d) → 4 ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun q => 3^e+1 < q ∧ ¬ q ∣ 2^(padicValNat 2 n)+1 ∧ ¬ 3 ∣ q+1)).card ≤ K

def H2 : Prop :=
  ∀ e : ℕ, 300 < e → ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) → n.factorization 3 = e →
    Odd e → (e = 5 ∨ e = 7 ∨ e = 11 ∨ e = 13 ∨ e = 19 ∨ 41 ≤ e) →
    (∀ d ∈ ({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ),
      e % (2*d) ≠ d) → 4 ≤ padicValNat 2 n →
    (n.primeFactors.filter (fun q => 3^e+1 < q ∧ ¬ q ∣ 2^(padicValNat 2 n)+1 ∧ ¬ 3 ∣ q+1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2.H1 := by
  intro h1 h2 e
  by_cases hle : e ≤ 300
  · exact h1 e hle
  · exact h2 e (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R2_H4_R2_H1_R1

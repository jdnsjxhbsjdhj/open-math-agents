import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R2

/-!
Split H2 at B = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R2_H2_R1

open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p) →
    ∀ r k : ℕ, r.Prime → 131 ≤ r → r ≤ B → r^(2*k+1) ∣ padicValNat 2 n / 2 →
      (n.primeFactors.filter (fun t => 11 ∣ t+1 ∧ Relation.TransGen
        (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (2^(2*r^(2*k+1))) t)).card ≤ C

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 8 = 0 → padicValNat 2 n % 4 = 2 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → ¬ 13 ∣ n →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ padicValNat 2 n → 131 ≤ p) →
    ∀ r k : ℕ, r.Prime → 131 ≤ r → r ≤ B → r^(2*k+1) ∣ padicValNat 2 n / 2 →
      (n.primeFactors.filter (fun t => 11 ∣ t+1 ∧ Relation.TransGen
        (fun u v : ℕ => v.Prime ∧ v ≠ 2 ∧ v ≠ 11 ∧ v ∣ u+1) (2^(2*r^(2*k+1))) t)).card ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H2_R1_H1_R2_H2_R1

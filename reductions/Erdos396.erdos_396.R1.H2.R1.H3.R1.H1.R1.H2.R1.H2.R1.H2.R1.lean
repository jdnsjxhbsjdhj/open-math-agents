import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Split tail 17 ≤ k at k = 317.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ k : ℕ, 17 ≤ k → k ≤ 317 → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    let L := k+2
    ∃ u X : ℕ, 2≤u ∧ L+1≤X ∧ L.factorial^2∣X ∧
      (∀ d : ℕ, 0<d → d≤L → ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧
        2*(u+1)*r.totient ≤ r ∧ X=d*y^r) ∧
      ∀ p : ℕ, p.Prime → L<p → ¬ p ∣ X → X%p≤L → p^u≤X →
        Nat.log p X / u ≤ ((Icc 1 (Nat.log p X)).filter
          (fun i => p ≤ 2*((X/p^i)%p))).card

def H2 : Prop :=
  ∀ k : ℕ, 317 < k → (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
    let L := k+2
    ∃ u X : ℕ, 2≤u ∧ L+1≤X ∧ L.factorial^2∣X ∧
      (∀ d : ℕ, 0<d → d≤L → ∃ r y : ℕ, 0<r ∧ 2≤y ∧ r∣X ∧
        2*(u+1)*r.totient ≤ r ∧ X=d*y^r) ∧
      ∀ p : ℕ, p.Prime → L<p → ¬ p ∣ X → X%p≤L → p^u≤X →
        Nat.log p X / u ≤ ((Icc 1 (Nat.log p X)).filter
          (fun i => p ≤ 2*((X/p^i)%p))).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 317
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

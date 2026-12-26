import OMAReductions.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 8 ≤ n → 4*n ≤ k^2 →
    (∀ i : Fin k, (n + i.val).Composite) →
    ∀ T : Finset (Fin k), T.card = 3 →
      (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 8 ≤ n → 4*n ≤ k^2 →
    (∀ i : Fin k, (n + i.val).Composite) →
    ∀ T : Finset (Fin k), T.card = 3 →
      (T.biUnion (fun i => (n + i.val).primeFactors)).card ≠ 2

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_Grimm_grimm_conjecture_R2_H2_R1_H1_R1_H1_R1

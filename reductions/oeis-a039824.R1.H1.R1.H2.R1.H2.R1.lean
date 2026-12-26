import OMAReductions.R_oeis_a039824_R1_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1

open Finset Polynomial OMA.S_oeis_a039824

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →
    (P n).coeff k = (P n).coeff (k+1) →
    ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 65 ≤ n → (n^2+n+9)/3 < k → k+1 < n^2-(n^2-n+4)/2 →
    (P n).coeff k = (P n).coeff (k+1) →
    ∃ t : ℕ, t ≤ n^2-5 ∧ (P n).coeff k < (P n).coeff t

theorem main : H1 → H2 → OMA.R_oeis_a039824_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_oeis_a039824_R1_H1_R1_H2_R1_H2_R1

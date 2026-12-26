import OMAReductions.R_oeis_a004642_R2_H2_R1

/-!
Split H1 interval 16 ≤ k at k = 316.
-/

namespace OMA.R_oeis_a004642_R2_H2_R1_H1_R1

open Ternary

def H1 : Prop :=
  ∀ k : ℕ, 16 ≤ k → k ≤ 316 → ∀ w : Fin (k+1) → Fin 2, ∀ r : ℕ,
    IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r →
      0 ∈ Nat.digits 3 (2^(r+2*3^k) / 3^(k+1))

def H2 : Prop :=
  ∀ k : ℕ, 316 < k → ∀ w : Fin (k+1) → Fin 2, ∀ r : ℕ,
    IsLeast {a : ℕ | ∀ i : Fin (k+1), 2^a/3^i.val%3 = (w i).val+1} r →
      0 ∈ Nat.digits 3 (2^(r+2*3^k) / 3^(k+1))

theorem main : H1 → H2 → OMA.R_oeis_a004642_R2_H2_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 316
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a004642_R2_H2_R1_H1_R1

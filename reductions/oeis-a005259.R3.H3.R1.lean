import OMAReductions.R_oeis_a005259_R3

/-!
Split H3 interval 2 ≤ m at m = 302.
-/

namespace OMA.R_oeis_a005259_R3_H3_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 302 → (∀ p r : ℕ, p.Prime → 5 ≤ p → (p % 8 = 3 ∨ p % 8 = 5) →
      (¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) → m ≠ p^(r+1)) →
    Irreducible (aperyPoly m) → Irreducible (aperyPoly (2*m))

def H2 : Prop :=
  ∀ m : ℕ, 302 < m → (∀ p r : ℕ, p.Prime → 5 ≤ p → (p % 8 = 3 ∨ p % 8 = 5) →
      (¬ 36 ^ (p-1) ≡ 1 [MOD p^2]) → m ≠ p^(r+1)) →
    Irreducible (aperyPoly m) → Irreducible (aperyPoly (2*m))

theorem main : H1 → H2 → OMA.R_oeis_a005259_R3.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 302
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a005259_R3_H3_R1

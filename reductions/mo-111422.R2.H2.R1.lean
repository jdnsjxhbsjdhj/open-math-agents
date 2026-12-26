import OMAReductions.R_mo_111422_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_111422_R2_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (∀ q : ℕ, q.Prime → q ∣ (2 ^ p - 1) → p ^ 2 ∣ q - 1) →
    ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (∀ q : ℕ, q.Prime → q ∣ (2 ^ p - 1) → p ^ 2 ∣ q - 1) →
    ∀ x : ZMod (2 ^ p - 1), x ^ p ≠ 2

theorem main : H1 → H2 → OMA.R_mo_111422_R2.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_111422_R2_H2_R1

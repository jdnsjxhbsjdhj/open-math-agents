import OMAReductions.R_mo_374788_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_374788_R2_H2_R1

open OMA.S_mo_374788 (a)

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ k →
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

def H2 : Prop :=
  ∀ p k : ℕ, 300 < p → p.Prime → p ≠ 2 → p ≠ 3 → 2 ≤ k →
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2)

theorem main : H1 → H2 → OMA.R_mo_374788_R2.H2 := by
  intro h1 h2 p k
  by_cases hle : p ≤ 300
  · exact h1 p k hle
  · exact h2 p k (by omega)

end OMA.R_mo_374788_R2_H2_R1

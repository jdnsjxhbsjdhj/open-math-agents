import OMAReductions.R_oeis_a321576_R2

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a321576_R2_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (2^p - 1 ≡ 1 [MOD p*p]) →
    ∃ d : ℕ, d ∣ 2^(p*p) - 1 ∧ ¬ (d ≡ 1 [MOD p*p])

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (2^p - 1 ≡ 1 [MOD p*p]) →
    ∃ d : ℕ, d ∣ 2^(p*p) - 1 ∧ ¬ (d ≡ 1 [MOD p*p])

theorem main : H1 → H2 → OMA.R_oeis_a321576_R2.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a321576_R2_H1_R1

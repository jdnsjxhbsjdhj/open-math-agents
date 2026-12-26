import OMAReductions.R_oeis_a240131_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a240131_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 541 < p → p % 4 = 1 →
    ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧
      (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 541 < p → p % 4 = 1 →
    ∃ a b t : ℕ, 0 < b ∧ (a^2+b^2).Prime ∧
      (t = 0 ∨ (2*t+1).Prime) ∧ ((⟨a,b⟩ : GaussianInt)^(2*t+1)).re.natAbs = p

theorem main : H1 → H2 → OMA.R_oeis_a240131_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a240131_R1_H1_R1_H1_R1

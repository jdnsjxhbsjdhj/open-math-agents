import OMAReductions.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p < 970000000000000 → IsMirimanoffPrime p → p = 11 ∨ p = 1006003

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p < 970000000000000 → IsMirimanoffPrime p → p = 11 ∨ p = 1006003

theorem main : H1 → H2 → OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_WieferichMirimanoffPrime_isMirimanoffPrime_iff_R1_H1_R1

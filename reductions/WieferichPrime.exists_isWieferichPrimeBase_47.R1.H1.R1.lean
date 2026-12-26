import OMAReductions.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1

/-!
Split H1 at a = 300.
-/

namespace OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1

open WieferichPrime

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → {p : ℕ | IsWieferichPrimeBase a p}.Infinite

theorem main : H1 → H2 → OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1.H1 := by
  intro h1 h2 a
  by_cases hle : a ≤ 300
  · exact h1 a hle
  · exact h2 a (by omega)

end OMA.R_WieferichPrime_exists_isWieferichPrimeBase_47_R1_H1_R1

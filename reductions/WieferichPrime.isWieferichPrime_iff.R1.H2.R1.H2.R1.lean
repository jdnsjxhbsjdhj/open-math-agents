import OMAReductions.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 300 → 2 ^ 64 ≤ p → p.Prime →
    orderOf (2 : ZMod p) = 2 * e → 64 ≤ e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 2 ^ e + 1 → False

def H2 : Prop :=
  ∀ p e : ℕ, 300 < p → 2 ^ 64 ≤ p → p.Prime →
    orderOf (2 : ZMod p) = 2 * e → 64 ≤ e → 2 * e ∣ p - 1 →
    p ^ 2 ∣ 2 ^ e + 1 → False

theorem main : H1 → H2 → OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1.H2 := by
  intro h1 h2 p e
  by_cases hle : p ≤ 300
  · exact h1 p e hle
  · exact h2 p e (by omega)

end OMA.R_WieferichPrime_isWieferichPrime_iff_R1_H2_R1_H2_R1

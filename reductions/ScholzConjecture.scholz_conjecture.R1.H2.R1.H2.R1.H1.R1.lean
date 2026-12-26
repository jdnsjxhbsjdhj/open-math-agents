import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1

/-!
Split H1 interval 0 < m at m = 300.
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → additionChainLength (2 * m) = additionChainLength m →
    ¬ (∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some (2 * m) ∧
      c.length = additionChainLength (2 * m) + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < c.length), ∃ j ∈ c, getElem c (i + 1) hi = getElem c i (by omega) + j) →
    ¬ (∃ value anchor : ℕ → ℕ,
      value 0 = 1 ∧ anchor 0 = 1 ∧ value (additionChainLength (2 * m)) = 2 * m ∧
      ∀ i < additionChainLength (2 * m), value i < value (i + 1) ∧
        (∃ j ≤ i, value (i + 1) = anchor i + value j) ∧
        (anchor (i + 1) = anchor i ∨ anchor (i + 1) = value (i + 1))) →
    additionChainLength (2 ^ (2 * m) - 1) ≤ 2 * m - 1 + additionChainLength (2 * m)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → additionChainLength (2 * m) = additionChainLength m →
    ¬ (∃ c : List ℕ, IsAdditionChain c ∧ c.getLast? = some (2 * m) ∧
      c.length = additionChainLength (2 * m) + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < c.length), ∃ j ∈ c, getElem c (i + 1) hi = getElem c i (by omega) + j) →
    ¬ (∃ value anchor : ℕ → ℕ,
      value 0 = 1 ∧ anchor 0 = 1 ∧ value (additionChainLength (2 * m)) = 2 * m ∧
      ∀ i < additionChainLength (2 * m), value i < value (i + 1) ∧
        (∃ j ≤ i, value (i + 1) = anchor i + value j) ∧
        (anchor (i + 1) = anchor i ∨ anchor (i + 1) = value (i + 1))) →
    additionChainLength (2 ^ (2 * m) - 1) ≤ 2 * m - 1 + additionChainLength (2 * m)

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H2_R1_H1_R1

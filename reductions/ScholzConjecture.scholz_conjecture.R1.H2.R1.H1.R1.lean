import OMAReductions.R_ScholzConjecture_scholz_conjecture_R1_H2_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Odd n →
    ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some n ∧
      cs.length = additionChainLength n + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n →
    ¬ (∃ cs : List ℕ, IsAdditionChain cs ∧ cs.getLast? = some n ∧
      cs.length = additionChainLength n + 1 ∧
      ∀ (i : ℕ) (hi : i + 1 < cs.length), ∃ j ∈ cs, cs[i + 1] = cs[i] + j) →
    additionChainLength (2 ^ n - 1) ≤ n - 1 + additionChainLength n

theorem main : H1 → H2 → OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_ScholzConjecture_scholz_conjecture_R1_H2_R1_H1_R1

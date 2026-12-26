import OMAReductions.R_ComplexityTheory_NP_ne_coNP_R10

/-!
Split H1 at k = 300.
-/

namespace OMA.R_ComplexityTheory_NP_ne_coNP_R10_H1_R1

open ComplexityTheory BitstringEncoding

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ L : DecisionProblem,
    (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
        (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) ∧
    ∀ C : ℕ, ¬ ∃ (S : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode S),
        (∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)) ∧
        ∀ x : List Bool, L x = false ↔
          ∃ w : List Bool, w.length ≤ C * (x.length ^ k + 1) ∧ S (x, w) = true

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ L : DecisionProblem,
    (∃ (a : ℕ) (R : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode R),
        (∀ n : ℕ, c.time n ≤ a * (n + 1)) ∧
        ∀ x : List Bool, L x = true ↔
          ∃ w : List Bool, w.length ≤ x.length ∧ R (x, w) = true) ∧
    ∀ C : ℕ, ¬ ∃ (S : List Bool × List Bool → Bool)
        (c : Turing.TM2ComputableInTime
          (BitstringEncoding.toEncoding :
            Computability.Encoding (List Bool × List Bool) Bool).encode
          (BitstringEncoding.toEncoding : Computability.Encoding Bool Bool).encode S),
        (∀ n : ℕ, c.time n ≤ C * (n ^ k + 1)) ∧
        ∀ x : List Bool, L x = false ↔
          ∃ w : List Bool, w.length ≤ C * (x.length ^ k + 1) ∧ S (x, w) = true

theorem main : H1 → H2 → OMA.R_ComplexityTheory_NP_ne_coNP_R10.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_ComplexityTheory_NP_ne_coNP_R10_H1_R1

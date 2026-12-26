import OMAReductions.R_oeis_a253897_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a253897_R1_H2_R1_H2_R1

open OMA.S_oeis_a253897 OMA.R_oeis_a253897_R1 Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
    (n + 52).Prime → (n + 52) % 4 = 3 →
    ∃ k : ℕ, 0 < k ∧
      ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ((fun l => l ++ [next l])^[n] (List.range' 1 50)).Perm (List.range' 1 (n + 50)) →
    (n + 52).Prime → (n + 52) % 4 = 3 →
    ∃ k : ℕ, 0 < k ∧
      ((fun l => l ++ [next l])^[n + k] (List.range' 1 50)).Perm (List.range' 1 (n + k + 50))

theorem main : H1 → H2 → OMA.R_oeis_a253897_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a253897_R1_H2_R1_H2_R1

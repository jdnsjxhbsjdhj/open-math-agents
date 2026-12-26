import OMAReductions.R_OeisA153330_conjecture2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA153330_conjecture2_R2_H1_R1

open OeisA153330

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 0 < n → collatzSteps n = some k →
    3 * 2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) <
      4 * (3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n)

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 0 < n → collatzSteps n = some k →
    3 * 2 ^ (k - ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card) <
      4 * (3 ^ ((Finset.range k).filter (fun i => collatzStep^[i] n % 2 = 1)).card * n)

theorem main : H1 → H2 → OMA.R_OeisA153330_conjecture2_R2.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_OeisA153330_conjecture2_R2_H1_R1

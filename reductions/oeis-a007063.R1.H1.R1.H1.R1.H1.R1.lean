import OMAReductions.R_oeis_a007063_R1_H1_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ n M : ℕ, n ≤ 300 → (∃ k : ℕ, M = 2 ^ (k + 2)) → n + 2 ≤ M → 4 * M < 6 * n + 2 →
    ∀ f : ℕ → ℕ, f 0 = 6 * n + 2 - 4 * M →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = n + t then 0
        else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1) →
      ∃ t, f t = n + t

def H2 : Prop :=
  ∀ n M : ℕ, 300 < n → (∃ k : ℕ, M = 2 ^ (k + 2)) → n + 2 ≤ M → 4 * M < 6 * n + 2 →
    ∀ f : ℕ → ℕ, f 0 = 6 * n + 2 - 4 * M →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = n + t then 0
        else if f t < n + t then 2 * (n + t - f t) else 2 * (f t - (n + t)) - 1) →
      ∃ t, f t = n + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n M
  by_cases hle : n ≤ 300
  · exact h1 n M hle
  · exact h2 n M (by omega)

end OMA.R_oeis_a007063_R1_H1_R1_H1_R1_H1_R1

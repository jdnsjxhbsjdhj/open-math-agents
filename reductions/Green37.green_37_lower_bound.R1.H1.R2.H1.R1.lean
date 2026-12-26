import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R2

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ k : ℕ, 0 < k ∧ ∃ t₀ : ℕ,
    ∀ t : ℕ, t₀ ≤ t → ∀ S : Finset (ZMod (2 ^ (t + 1))),
      (∀ d : ZMod (2 ^ (t + 1)), Odd d.val →
        ∃ a : ZMod (2 ^ (t + 1)), ∀ j : ℕ, j < k → a + j • d ∈ S) →
      (2 ^ (t + 1)) ^ n ≤ S.card ^ (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ k : ℕ, 0 < k ∧ ∃ t₀ : ℕ,
    ∀ t : ℕ, t₀ ≤ t → ∀ S : Finset (ZMod (2 ^ (t + 1))),
      (∀ d : ZMod (2 ^ (t + 1)), Odd d.val →
        ∃ a : ZMod (2 ^ (t + 1)), ∀ j : ℕ, j < k → a + j • d ∈ S) →
      (2 ^ (t + 1)) ^ n ≤ S.card ^ (n + 1)

theorem main : H1 → H2 → OMA.R_Green37_green_37_lower_bound_R1_H1_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Green37_green_37_lower_bound_R1_H1_R2_H1_R1

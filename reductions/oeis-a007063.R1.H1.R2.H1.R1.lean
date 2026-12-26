import OMAReductions.R_oeis_a007063_R1_H1_R2

/-!
Split H1 at i = 300.
-/

namespace OMA.R_oeis_a007063_R1_H1_R2_H1_R1

def H1 : Prop :=
  ∀ i p : ℕ, i ≤ 300 → 1 ≤ i → 1 ≤ p → p < 2 * i → 2 * i ≤ p + 3 →
    ∀ f : ℕ → ℕ, f 0 = p →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = i + t then 0
        else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
      ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T,
        m * ((f t - f (t + L)) + (f (t + L) - f t)) ≤ i + t

def H2 : Prop :=
  ∀ i p : ℕ, 300 < i → 1 ≤ i → 1 ≤ p → p < 2 * i → 2 * i ≤ p + 3 →
    ∀ f : ℕ → ℕ, f 0 = p →
      (∀ t, f (t + 1) =
        if f t = 0 ∨ f t = i + t then 0
        else if f t < i + t then 2 * (i + t - f t) else 2 * (f t - (i + t)) - 1) →
      ∃ L : ℕ, 0 < L ∧ ∀ m : ℕ, ∃ T : ℕ, ∀ t ≥ T,
        m * ((f t - f (t + L)) + (f (t + L) - f t)) ≤ i + t

theorem main : H1 → H2 → OMA.R_oeis_a007063_R1_H1_R2.H1 := by
  intro h1 h2 i p
  by_cases hle : i ≤ 300
  · exact h1 i p hle
  · exact h2 i p (by omega)

end OMA.R_oeis_a007063_R1_H1_R2_H1_R1

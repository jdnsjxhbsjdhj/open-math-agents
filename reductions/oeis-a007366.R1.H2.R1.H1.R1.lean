import OMAReductions.R_oeis_a007366_R1_H2_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a007366_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ k x : ℕ, k ≤ 300 → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

def H2 : Prop :=
  ∀ k x : ℕ, 300 < k → 0 < x → 8 ∣ x → ¬ 16 ∣ x → ¬ 3 ∣ x →
    25 ∣ x → 121 ∣ x → 529 ∣ x → 2209 ∣ x →
    {m : ℕ | m.totient = k} ≠ {x, 3 * (x / 2)}

theorem main : H1 → H2 → OMA.R_oeis_a007366_R1_H2_R1.H1 := by
  intro h1 h2 k x
  by_cases hle : k ≤ 300
  · exact h1 k x hle
  · exact h2 k x (by omega)

end OMA.R_oeis_a007366_R1_H2_R1_H1_R1

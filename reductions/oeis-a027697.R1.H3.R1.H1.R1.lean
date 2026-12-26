import OMAReductions.R_oeis_a027697_R1_H3_R1

/-!
Split H1 at B = 300.
-/

namespace OMA.R_oeis_a027697_R1_H3_R1_H1_R1

open Filter OMA.S_oeis_a027697

def H1 : Prop :=
  ∀ B : ℕ, B ≤ 300 → ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

def H2 : Prop :=
  ∀ B : ℕ, 300 < B → ∀ᶠ x : ℕ in atTop, x.Prime ∧ Odd (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x + B ≤
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1_H3_R1.H1 := by
  intro h1 h2 B
  by_cases hle : B ≤ 300
  · exact h1 B hle
  · exact h2 B (by omega)

end OMA.R_oeis_a027697_R1_H3_R1_H1_R1

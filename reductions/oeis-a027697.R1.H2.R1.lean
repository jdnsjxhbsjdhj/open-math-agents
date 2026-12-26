import OMAReductions.R_oeis_a027697_R1

/-!
Split H2 at x = 300.
-/

namespace OMA.R_oeis_a027697_R1_H2_R1

open Filter OMA.S_oeis_a027697

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → x.Prime ∧ Even (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x <
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → x.Prime ∧ Even (s2 x) →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x ≠ 1 →
    Nat.count (fun p => p.Prime ∧ Even (s2 p)) x <
      Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1.H2 := by
  intro h1 h2 x
  by_cases hle : x ≤ 300
  · exact h1 x hle
  · exact h2 x (by omega)

end OMA.R_oeis_a027697_R1_H2_R1

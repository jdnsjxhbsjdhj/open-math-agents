import OMAReductions.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1

/-!
Split H2 at d = 0.
-/

namespace OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a322051

def H1 : Prop :=
  ∀ d : ℤ, d ≤ 0 → ∀ C N : ℕ, ∃ n ≥ N,
    C * ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + p.2 + d = 3 * (2:ℤ)^n)).card < 2^n

def H2 : Prop :=
  ∀ d : ℤ, 0 < d → ∀ C N : ℕ, ∃ n ≥ N,
    C * ((gen (2^n) \ gen (2^n-1)).filter
      (fun p => p.1 + p.2 + d = 3 * (2:ℤ)^n)).card < 2^n

theorem main : H1 → H2 → OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 d
  by_cases hle : d ≤ 0
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_oeis_a322051_R1_H1_R1_H1_R1_H1_R1_H2_R1

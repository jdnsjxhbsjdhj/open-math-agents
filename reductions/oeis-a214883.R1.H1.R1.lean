import OMAReductions.R_oeis_a214883_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_oeis_a214883_R1_H1_R1

def H1 : Prop :=
  ∀ d r : ℕ, d ≤ 300 → 1 < d → Nat.Coprime d 5 → IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
            (OMA.S_oeis_a214883.a n : ℂ) / (d : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ d r : ℕ, 300 < d → 1 < d → Nat.Coprime d 5 → IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
            (OMA.S_oeis_a214883.a n : ℂ) / (d : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a214883_R1.H1 := by
  intro h1 h2 d r
  by_cases hle : d ≤ 300
  · exact h1 d r hle
  · exact h2 d r (by omega)

end OMA.R_oeis_a214883_R1_H1_R1

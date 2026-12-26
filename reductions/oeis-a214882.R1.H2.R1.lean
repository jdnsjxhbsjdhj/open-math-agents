import OMAReductions.R_oeis_a214882_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_oeis_a214882_R1_H2_R1

def H1 : Prop :=
  ∀ d r : ℕ, d ≤ 300 → 1 < d → d % 2 = 1 → ¬ IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
            (OMA.S_oeis_a214882.a n : ℂ) / (d : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0)

def H2 : Prop :=
  ∀ d r : ℕ, 300 < d → 1 < d → d % 2 = 1 → ¬ IsPrimePow d → 1 ≤ r → r < d → Nat.Coprime r d →
    Filter.Tendsto
      (fun N : ℕ =>
        (∑ n ∈ Finset.Icc 1 N,
          Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) *
            (OMA.S_oeis_a214882.a n : ℂ) / (d : ℂ))) / (N : ℂ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a214882_R1.H2 := by
  intro h1 h2 d r
  by_cases hle : d ≤ 300
  · exact h1 d r hle
  · exact h2 d r (by omega)

end OMA.R_oeis_a214882_R1_H2_R1

import OMAReductions.R_oeis_a329073_R1_H4_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a329073_R1_H4_R1_H2_R1

open OMA.S_oeis_a329073

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 < p →
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 < p →
    CongSq (S0 (-50) p)
      ((∑ n ∈ Finset.range p, ∑ k ∈ Finset.range (n + 1),
          (-4 : ℤ) ^ k * (n.choose k : ℤ) ^ 2 * ((n - k).choose k : ℤ) ^ 2 : ℤ) : ℚ) p

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1_H4_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a329073_R1_H4_R1_H2_R1

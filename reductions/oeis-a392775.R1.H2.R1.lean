import OMAReductions.R_oeis_a392775_R1

/-!
Split H2 at c = 0.
-/

namespace OMA.R_oeis_a392775_R1_H2_R1

open OMA.S_oeis_a392775

def H1 : Prop :=
  ∀ c : ℤ, c ≤ 0 → (c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) →
    Filter.Tendsto (fun n : ℕ => (leastModulus c n : ℝ) / n) Filter.atTop (nhds 4)

def H2 : Prop :=
  ∀ c : ℤ, 0 < c → (c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) →
    Filter.Tendsto (fun n : ℕ => (leastModulus c n : ℝ) / n) Filter.atTop (nhds 4)

theorem main : H1 → H2 → OMA.R_oeis_a392775_R1.H2 := by
  intro h1 h2 c
  by_cases hle : c ≤ 0
  · exact h1 c hle
  · exact h2 c (by omega)

end OMA.R_oeis_a392775_R1_H2_R1

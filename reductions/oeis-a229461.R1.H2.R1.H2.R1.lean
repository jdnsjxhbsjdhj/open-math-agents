import OMAReductions.R_oeis_a229461_R1_H2_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a229461_R1_H2_R1_H2_R1

open OMA.S_oeis_a229461
open OMA.R_oeis_a229461_R1 (not_noPentagon_of_exists)

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → 1848 < k → p.Prime → k + 1 = 2 * p → ¬ 3 ∣ k →
    (∀ c y : ℕ, Odd c → c ^ 2 < k → 0 < y → y < c → Even y → ¬ c ∣ k + y ^ 2) →
    ¬ NoPentagon k

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → 1848 < k → p.Prime → k + 1 = 2 * p → ¬ 3 ∣ k →
    (∀ c y : ℕ, Odd c → c ^ 2 < k → 0 < y → y < c → Even y → ¬ c ∣ k + y ^ 2) →
    ¬ NoPentagon k

theorem main : H1 → H2 → OMA.R_oeis_a229461_R1_H2_R1.H2 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_oeis_a229461_R1_H2_R1_H2_R1

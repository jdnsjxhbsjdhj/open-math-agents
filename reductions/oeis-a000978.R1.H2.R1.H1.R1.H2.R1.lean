import OMAReductions.R_oeis_a000978_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a000978

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 79 ≤ p → p % 4 = 1 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 3 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 79 ≤ p → p % 4 = 1 →
    S (W p) (p - 1) = S (W p) 0 → ¬ (W p).Prime →
    2 * p ∣ (W p).minFac - 1 → (W p).minFac % 8 = 3 →
    S (W p).minFac (p - 1) = S (W p).minFac 0 → (W p).minFac ^ 2 ≤ W p → False

theorem main : H1 → H2 → OMA.R_oeis_a000978_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a000978_R1_H2_R1_H1_R1_H2_R1

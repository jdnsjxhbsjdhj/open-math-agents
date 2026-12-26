import OMAReductions.R_oeis_a018894_R1
import Mathlib

open OMA.S_oeis_a018894

namespace OMA.R_oeis_a018894_R1_H2_R1

/-- Every record `t > 840` whose prime divisors form an initial segment of the primes satisfies
    `ratio t > ratio 840 = 15 > 225/16`, hence cannot be `5`-smooth and must be divisible by `210`. -/
def H1 : Prop :=
  ∀ t : ℕ, 840 < t → IsRecord t → 30 ∣ t →
    (∀ q p : ℕ, q.Prime → p.Prime → q < p → p ∣ t → q ∣ t) → 210 ∣ t

/-- Corneth's predecessor step on `(300, 840]` together with the `210`-divisible tail `t > 840`. -/
def H2 : Prop :=
  (∀ t : ℕ, 300 < t → t ≤ 840 → IsRecord t → 30 ∣ t →
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ IsRecord (t / p)) ∧
  (∀ t : ℕ, 840 < t → IsRecord t → 210 ∣ t →
    (∀ q p : ℕ, q.Prime → p.Prime → q < p → p ∣ t → q ∣ t) →
    ∃ p : ℕ, p.Prime ∧ p ∣ t ∧ IsRecord (t / p))

theorem main : H1 → H2 → OMA.R_oeis_a018894_R1.H2 := by
  intro h1 h2 t ht300 hrec h30 hclosed
  by_cases hle : t ≤ 840
  · exact h2.1 t ht300 hle hrec h30
  · have h840 : 840 < t := by omega
    exact h2.2 t h840 hrec (h1 t h840 hrec h30 hclosed) hclosed

end OMA.R_oeis_a018894_R1_H2_R1

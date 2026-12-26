import OMAReductions.R_oeis_a000215_R2_H4_R2

/-!
Split H2 at s = 300.
-/

namespace OMA.R_oeis_a000215_R2_H4_R2_H2_R1

def H1 : Prop :=
  ∀ s p : ℕ, s ≤ 300 → 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

def H2 : Prop :=
  ∀ s p : ℕ, 300 < s → 33 ≤ s → p.Prime → p ≠ 2 → s < p →
    (∀ q : ℕ, q.Prime → q ∣ 4*s*p → q ≤ p) →
    4*s*p - 1 ∣ 2^(4*s) - 1 →
    ¬ (4*s*p + 1) * ((4*s*p)^2 + 1) ∣ 2^(4*s*p) - 1

theorem main : H1 → H2 → OMA.R_oeis_a000215_R2_H4_R2.H2 := by
  intro h1 h2 s p
  by_cases hle : s ≤ 300
  · exact h1 s p hle
  · exact h2 s p (by omega)

end OMA.R_oeis_a000215_R2_H4_R2_H2_R1

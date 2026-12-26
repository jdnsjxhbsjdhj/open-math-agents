import OMAReductions.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1_H2_R1

open StableMarriage

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ (T : ℕ) (start duration : Fin (2 ^ k) → Fin (2 ^ k) → ℕ),
      T ≤ (2 ^ k) * (2 ^ k) →
      (∀ m w, start m w + duration m w ≤ T) →
      (∀ t < T,
        (∀ m, ∃! w, start m w ≤ t ∧ t < start m w + duration m w) ∧
        (∀ w, ∃! m, start m w ≤ t ∧ t < start m w + duration m w)) →
      {a : Matching (2 ^ k) | (∀ m, 0 < duration m (a m)) ∧
        ∀ m w, 0 < duration m w → start m w < start m (a m) →
          start m w ≤ start (a.symm w) w}.ncard ≤ IrvingLeather.irvingLeatherCount k

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ (T : ℕ) (start duration : Fin (2 ^ k) → Fin (2 ^ k) → ℕ),
      T ≤ (2 ^ k) * (2 ^ k) →
      (∀ m w, start m w + duration m w ≤ T) →
      (∀ t < T,
        (∀ m, ∃! w, start m w ≤ t ∧ t < start m w + duration m w) ∧
        (∀ w, ∃! m, start m w ≤ t ∧ t < start m w + duration m w)) →
      {a : Matching (2 ^ k) | (∀ m, 0 < duration m (a m)) ∧
        ∀ m w, 0 < duration m w → start m w < start m (a m) →
          start m w ≤ start (a.symm w) w}.ncard ≤ IrvingLeather.irvingLeatherCount k

theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_IrvingLeather_irving_leather_pow_two_R1_H3_R1_H2_R1

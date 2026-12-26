import OMAReductions.R_oeis_a318239_R1

namespace OMA.R_oeis_a318239_R1_H3_R1

open OMA.S_oeis_a318239

/-- At the candidate prime, 45 is least and every smaller attainable value has occurred. -/
def H1 : Prop := IsLeastPrimitiveRoot 45 95525767 ∧
  ∀ j < 45, (∃ q, IsLeastPrimitiveRoot j q) → ∃ q < 95525767, IsLeastPrimitiveRoot j q

/-- Minimality among primes passing the quadratic and group order restrictions. -/
def H2 : Prop := ∀ p : ℕ, 2 < p → p < 95525767 → p.Prime →
  (p % 5 = 2 ∨ p % 5 = 3) →
  (∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 2 ∧ r ≠ 2 ∧ q ≠ r ∧ q ∣ p - 1 ∧ r ∣ p - 1) →
  ¬ IsLeastPrimitiveRoot 45 p

/-- The remaining maximality claim for odd record indices. -/
def H3 : Prop := ∀ k : ℕ, 45 < k → Odd k → ¬ IsRecord k

/-- A least primitive root equal to 45 implies both restrictions. -/
def H4 : Prop := ∀ p : ℕ, IsLeastPrimitiveRoot 45 p → 2 < p ∧ (p % 5 = 2 ∨ p % 5 = 3) ∧
  ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≠ 2 ∧ r ≠ 2 ∧ q ≠ r ∧ q ∣ p - 1 ∧ r ∣ p - 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a318239_R1.H3 := by
  intro ⟨root, smaller⟩ earlier upper restrict
  have record : IsRecord 45 := by
    refine ⟨by decide, 95525767, root, ?_, smaller⟩
    intro p hp hroot
    obtain ⟨hgt, hmod, hfac⟩ := restrict p hroot
    exact earlier p hgt hp hroot.1 hmod hfac hroot
  refine ⟨⟨record, by decide⟩, ?_⟩
  intro k hk
  change IsRecord k ∧ Odd k at hk
  by_contra! h
  exact upper k h hk.2 hk.1

end OMA.R_oeis_a318239_R1_H3_R1

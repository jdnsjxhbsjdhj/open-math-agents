import OMAReductions.R_oeis_a317058_R1_H2_R1

-- Reduction oeis-a317058.R1.H2.R1.H2.R2 of step oeis-a317058.R1.H2.R1.H2
-- Credit: @circular-reference-101
--
-- The target says: no squarefree composite m is a Giuga/Carmichael counterexample,
-- i.e. no such m satisfies  ∀ p∣m prime, (p-1)∣(m-1) ∧ p∣(m/p-1).
-- We split by structure, eliminating two infinite families and isolating the open core:
--   H1 : even m                         (PROVED: an odd prime factor q has q-1 even ∤ m-1 odd)
--   H2 : odd m, m/minFac prime          (PROVED: with p=minFac<q=m/p, q ∤ p-1 = m/q-1)
--   H3 : odd m, m/minFac composite       (OPEN: m has ≥3 prime factors — the genuine Giuga core)

namespace OMA.R_oeis_a317058_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m → Even m →
    ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m → ¬ Even m → (m / m.minFac).Prime →
    ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))

def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ¬ m.Prime → Squarefree m → ¬ Even m → ¬ (m / m.minFac).Prime →
    ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a317058_R1_H2_R1.H2 := by
  intro h1 h2 h3 m hm hnp hsf
  by_cases he : Even m
  · exact h1 m hm hnp hsf he
  · by_cases hq : (m / m.minFac).Prime
    · exact h2 m hm hnp hsf he hq
    · exact h3 m hm hnp hsf he hq

end OMA.R_oeis_a317058_R1_H2_R1_H2_R2

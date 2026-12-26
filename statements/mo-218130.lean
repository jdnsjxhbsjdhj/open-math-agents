import Mathlib

/- Genus-one Heegaard gluing on torus homology. A meridian column extends to an orientation-reversing integral gluing matrix exactly for primitive slopes. All completions differ by meridian twists. No higher-genus classification or topological realization is proved. -/
namespace OMA.S_mo_218130

theorem main :
    ∀ p q : ℤ, IsCoprime p q ↔
      ∃ r s : ℤ, p * s - q * r = -1 ∧
        ∀ u v : ℤ, p * v - q * u = -1 →
          ∃ k : ℤ, u = r + k * p ∧ v = s + k * q := by
  sorry

end OMA.S_mo_218130

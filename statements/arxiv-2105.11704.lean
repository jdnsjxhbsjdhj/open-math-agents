import Mathlib

/-!
# Hilbert basis for the cyclic quotient cone

Massimo Bianchi, Ugo Bruzzo, Pietro Fré, and Dario Martelli,
*Resolution a la Kronheimer of ℂ³/Γ singularities and the Monge-Ampere
equation for Ricci-flat Kaehler metrics in view of D3-brane solutions
of supergravity*, Appendix A, Hilbert basis for ℂ³/ℤ₄.
https://arxiv.org/abs/2105.11704

The integral points of the dual cone are the nonnegative integral pairings
with (1,0,0), (-1,2,0), and (0,-1,2). The nine listed points generate this
additive monoid, and every generating subset of the cone contains them.
-/

namespace OMA.S_arxiv_2105_11704

def conePoints : Set (ℤ × ℤ × ℤ) :=
  {v | 0 ≤ v.1 ∧ v.1 ≤ 2 * v.2.1 ∧ v.2.1 ≤ 2 * v.2.2}

def hilbertBasis : Set (ℤ × ℤ × ℤ) :=
  {(4, 2, 1), (0, 2, 1), (0, 0, 1), (1, 1, 1), (0, 1, 1),
    (1, 2, 1), (2, 1, 1), (2, 2, 1), (3, 2, 1)}

theorem main :
    (AddSubmonoid.closure hilbertBasis : Set (ℤ × ℤ × ℤ)) = conePoints ∧
    ∀ S : Set (ℤ × ℤ × ℤ), S ⊆ conePoints →
      (AddSubmonoid.closure S : Set (ℤ × ℤ × ℤ)) = conePoints → hilbertBasis ⊆ S := by
  sorry

end OMA.S_arxiv_2105_11704

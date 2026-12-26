import Mathlib

namespace OMA.S_mo_137626

/- For two finite sectors with involutions permuting a weighted basis, the half-sum of four traces equals the weight of one representative per orbit in each sector. Fixed basis elements give the inserted traces. Twisted sector existence and modular covariance are external. -/

theorem main : ∀ (I : Type) [Fintype I] [LinearOrder I]
    (g : Bool → I ≃ I) (w : Bool → I → ℂ),
    (∀ b i, g b (g b i) = i) → (∀ b i, w b (g b i) = w b i) →
    (∑ b, ((∑ i, w b i) + ∑ i, if g b i = i then w b i else 0)) / 2 =
      ∑ b, ∑ i, if i ≤ g b i then w b i else 0 := by sorry

end OMA.S_mo_137626

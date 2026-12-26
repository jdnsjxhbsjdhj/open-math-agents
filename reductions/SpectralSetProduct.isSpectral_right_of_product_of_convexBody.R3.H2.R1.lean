import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1

open MeasureTheory SpectralSetProduct

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 300 → 0 < n → n ≤ 3 → 0 < m → spectralProductImpliesRightSpectral n m

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → 0 < n → n ≤ 3 → 0 < m → spectralProductImpliesRightSpectral n m

theorem main : H1 → H2 → OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3.H2 := by
  intro h1 h2 n m
  by_cases hle : n ≤ 300
  · exact h1 n m hle
  · exact h2 n m (by omega)

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H2_R1

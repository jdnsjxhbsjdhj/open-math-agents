import Mathlib

/- Relative Frobenius height formula in a divisor model. For a Hodge line whose local rational frames pull back by p-th powers, the weighted degree scales by p and the height jump is computed explicitly. Assumes the frame description and a finite support containing all contributions. General isogenies are outside this model. -/
namespace OMA.S_mo_369518

theorem main :
    ∀ (ι M : Type) [Fintype ι] [CommGroup M] (p : ℕ)
      (deg : ι → ℤ) (ord : ι → M → ℤ)
      (f g : ι → M),
      (∀ i x y, ord i (x * y) = ord i x + ord i y) →
      (∀ i, g i = f i ^ p) →
      let h := fun a : ι → M => ∑ i, deg i * ord i (a i)
      h g - h f = ((p : ℤ) - 1) * h f := by
  sorry

end OMA.S_mo_369518

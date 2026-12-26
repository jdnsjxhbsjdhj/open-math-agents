import OMAReductions.R_Green40_green_40_variants_arbitrary_subsets_R1_H1_R1

/-!
Split H1 at K = 300.
-/

namespace OMA.R_Green40_green_40_variants_arbitrary_subsets_R1_H1_R1_H1_R1

open Green40 Filter Topology
open scoped Pointwise BigOperators ENNReal

def H1 : Prop :=
  ∀ K : ℕ, K ≤ 300 → ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ C : Finset (𝔽₂ m),
      C + Finset.univ.filter (fun x : 𝔽₂ m => hammingNorm x = 2 * j) = Finset.univ →
      K * 2 ^ m ≤ C.card * m.choose (2 * j)

def H2 : Prop :=
  ∀ K : ℕ, 300 < K → ∀ᶠ j : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
    ∀ C : Finset (𝔽₂ m),
      C + Finset.univ.filter (fun x : 𝔽₂ m => hammingNorm x = 2 * j) = Finset.univ →
      K * 2 ^ m ≤ C.card * m.choose (2 * j)

theorem main : H1 → H2 → OMA.R_Green40_green_40_variants_arbitrary_subsets_R1_H1_R1.H1 := by
  intro h1 h2 K
  by_cases hle : K ≤ 300
  · exact h1 K hle
  · exact h2 K (by omega)

end OMA.R_Green40_green_40_variants_arbitrary_subsets_R1_H1_R1_H1_R1

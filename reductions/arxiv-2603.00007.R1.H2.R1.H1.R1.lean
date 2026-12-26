import OMAReductions.R_arxiv_2603_00007_R1_H2_R1

/-!
Split H1 at d = 300.
-/

namespace OMA.R_arxiv_2603_00007_R1_H2_R1_H1_R1

open scoped BigOperators
open Set OMA.S_arxiv_2603_00007 OMA.R_arxiv_2603_00007_R1

def H1 : Prop :=
  ∀ d : ℕ, d ≤ 300 → (hd : d = 3 ∨ d = 4) → ∀ K : Set (Space d),
    IsCompact K → StrictConvex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (∀ i : Fin d, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
    Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨d - 1, by omega⟩) <
      Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨0, by omega⟩) →
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      2 * (∏ i : Fin d,
        Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i)) - 1

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → (hd : d = 3 ∨ d = 4) → ∀ K : Set (Space d),
    IsCompact K → StrictConvex ℝ K → (interior K).Nonempty → (∀ x ∈ K, -x ∈ K) →
    (∀ i : Fin d, successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i ≤ 1) →
    Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨d - 1, by omega⟩) <
      Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d)))
        ⟨0, by omega⟩) →
    ((K ∩ lattice (LinearEquiv.refl ℝ (Space d))).ncard : ℤ) ≤
      2 * (∏ i : Fin d,
        Int.ceil (2 / successiveMin K (lattice (LinearEquiv.refl ℝ (Space d))) i)) - 1

theorem main : H1 → H2 → OMA.R_arxiv_2603_00007_R1_H2_R1.H1 := by
  intro h1 h2 d
  by_cases hle : d ≤ 300
  · exact h1 d hle
  · exact h2 d (by omega)

end OMA.R_arxiv_2603_00007_R1_H2_R1_H1_R1

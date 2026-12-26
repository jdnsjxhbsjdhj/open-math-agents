import OMAStatements.S_opg_torsion_for_subsets_of_mathbb_r_3

/-!
# Topological-Embedding Reduction for Torsion in `π₁` of Subsets of `ℝ³` (`R1`)

Reduces `opg-torsion-for-subsets-of-mathbb-r-3` to:
- `H1`: existence of a topological space `Y : Type` admitting a topological embedding
  `f : Y → EuclideanSpace ℝ (Fin 3)` and a basepoint `y : Y` such that `FundamentalGroup Y y`
  contains a nontrivial element of finite order,
- `H2`: homeomorphism invariance of finite-order nontrivial elements in `FundamentalGroup`.

Unconditionally constructs `X := Set.range f` and the homeomorphism `Y ≃ₜ X` from
`Topology.IsEmbedding.toHomeomorph` and applies `H2`.
-/

namespace OMA.R_opg_torsion_for_subsets_of_mathbb_r_3_R1

/-- Existence of a space embeddable in `ℝ³` whose fundamental group has nontrivial torsion. -/
def H1 : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (f : Y → EuclideanSpace ℝ (Fin 3)),
    Topology.IsEmbedding f ∧
    ∃ (y : Y) (g : FundamentalGroup Y y) (n : ℕ), 0 < n ∧ g ≠ 1 ∧ g ^ n = 1

/-- Homeomorphism invariance of nontrivial torsion elements in `FundamentalGroup`. -/
def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (X : Set (EuclideanSpace ℝ (Fin 3)))
    (e : Y ≃ₜ X) (y : Y),
    (∃ (g : FundamentalGroup Y y) (n : ℕ), 0 < n ∧ g ≠ 1 ∧ g ^ n = 1) →
    ∃ (g' : FundamentalGroup X (e y)) (n : ℕ), 0 < n ∧ g' ≠ 1 ∧ g' ^ n = 1

theorem main : H1 → H2 → type_of% @OMA.S_opg_torsion_for_subsets_of_mathbb_r_3.main := by
  intro h1 h2
  rcases h1 with ⟨Y, tY, f, hf, y, g, n, hn, hne, hpow⟩
  let _ : TopologicalSpace Y := tY
  let e : Y ≃ₜ Set.range f := hf.toHomeomorph
  obtain ⟨g', m, hm, hne', hpow'⟩ := h2 Y (Set.range f) e y ⟨g, n, hn, hne, hpow⟩
  exact ⟨Set.range f, e y, g', m, hm, hne', hpow'⟩

end OMA.R_opg_torsion_for_subsets_of_mathbb_r_3_R1

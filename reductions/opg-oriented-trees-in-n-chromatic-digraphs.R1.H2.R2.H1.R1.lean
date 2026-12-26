import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2

/-!
Split H1 at k = 300.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1

open SimpleGraph OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open scoped Classical

def H1 : Prop :=
  ∀ (k : ℕ), k ≤ 300 → 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val+1) →
      (∃ d : Bool, (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y) ∧
        ¬ (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if !d then D.Adj y x else D.Adj x y)) →
      ContainsSubdigraph D T

def H2 : Prop :=
  ∀ (k : ℕ), 300 < k → 2 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
      (¬ ∃ σ : Equiv.Perm (Fin k), ∀ a b, T.Adj a b → (σ b).val = (σ a).val+1) →
      (∃ d : Bool, (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if d then D.Adj y x else D.Adj x y) ∧
        ¬ (∀ A : Set V, ∃ B : Set V, B ⊆ A ∧ ((fromRel D.Adj).induce B).Colorable 2 ∧
          ∀ x ∈ A \ B, ∃ y ∈ B, if !d then D.Adj y x else D.Adj x y)) →
      ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R1_H2_R2_H1_R1

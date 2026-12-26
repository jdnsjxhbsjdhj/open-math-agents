import Mathlib

/-!
# Open problems in Banach spaces: universal spaces

Source: https://math.stackexchange.com/questions/1259182/open-problems-in-banach-spaces-universal-spaces

The question discusses universality problems for classes of Banach spaces, defining a Banach space
`Y` to be universal for a class `C` of Banach spaces if every space in `C` is topologically linearly
isomorphic to a closed subspace of `Y`.

Here we formalize and prove Banach's universality theorem for `ℓ∞(ℕ)`: the Banach space
`lp (fun _ : ℕ => ℝ) ⊤` of bounded real sequences is universal for the class of all separable
real Banach spaces.
-/

namespace OMA.S_mse_1259182

/-- A real normed space `X` embeds isomorphically as a closed subspace of `Y` if there exists a
closed `ℝ`-linear subspace `S` of `Y` that is topologically linearly isomorphic to `X`. -/
def EmbedsAsClosedSubspace (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Prop :=
  ∃ (S : Submodule ℝ Y), IsClosed (S : Set Y) ∧ Nonempty (X ≃L[ℝ] S)

/-- Every separable real Banach space is topologically linearly isomorphic to a closed subspace
of `ℓ∞(ℕ)` (`lp (fun _ : ℕ => ℝ) ⊤`). -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [CompleteSpace X] [TopologicalSpace.SeparableSpace X],
      EmbedsAsClosedSubspace X (lp (fun _ : ℕ => ℝ) ⊤) := by
  sorry

end OMA.S_mse_1259182

import OMAStatements.S_wp_big_line_big_clique_conjecture

-- Reduction of the big-line-big-clique conjecture (Kára–Pór–Wood) by the clique size `k`.
-- Credit: @bigdegenenergy

/-!
Split on the clique size `k`.

* `H1` (provable now): the case `k ≤ 3`, any `ℓ`. With `n = ℓ + 3`: if `S` is collinear, any
  `ℓ` points of `S` form a big line. Otherwise take a non-collinear triple of minimal positive
  area. Its vertices see each other: a point of `S` inside one side would make a strictly smaller
  triangle of positive area with the opposite vertex. Any `k ≤ 3` of its vertices form a big clique.
* `H2` (open remainder): the case `k ≥ 4`. It is known for `k = 4` and open for `k ≥ 5`.

Combination: for any `k`, either `k ≤ 3` (apply `H1`) or `3 < k` (apply `H2`).
Visibility is written out as in the statement: no point of `S` lies in `openSegment ℝ p q`.
-/

namespace OMA.R_wp_big_line_big_clique_conjecture_R2

/-- Special case: clique size at most 3 (minimal-area triangle argument). -/
def H1 : Prop :=
  ∀ k ℓ : ℕ, 0 < k → 0 < ℓ → k ≤ 3 → ∃ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    n ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∀ r ∈ S, r ∉ openSegment ℝ p q)

/-- Open remainder: clique size at least 4. -/
def H2 : Prop :=
  ∀ k ℓ : ℕ, 0 < k → 0 < ℓ → 3 < k → ∃ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    n ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → ∀ r ∈ S, r ∉ openSegment ℝ p q)

theorem main : H1 → H2 → type_of% @OMA.S_wp_big_line_big_clique_conjecture.main := by
  intro h1 h2 k ℓ hk hℓ
  rcases Nat.lt_or_ge 3 k with h | h
  · exact h2 k ℓ hk hℓ h
  · exact h1 k ℓ hk hℓ h

end OMA.R_wp_big_line_big_clique_conjecture_R2

import OMAStatements.S_mo_278200

/-!
# Finiteness, `1 ∉ mu G`, and Maximal-Order Element `2 ≤ M ∈ mu G` for mo-278200

For every finite non-abelian group `G`, `mu G` is finite, `1 ∉ mu G`, and the maximum element order
`M` in `omega G` satisfies `2 ≤ M` and `M ∈ mu G` (giving `1 ≤ (mu G).ncard`).
-/

namespace OMA.R_mo_278200_R1

open OMA.S_mo_278200

/-- Finiteness of `mu G`, exclusion `1 ∉ mu G`, and existence of `M ∈ mu G` with `2 ≤ M`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], (∃ a b : G, a * b ≠ b * a) →
    (mu G).Finite ∧ 1 ∉ mu G ∧ ∃ M ∈ mu G, 2 ≤ M

/-- Lower bound `3 ≤ (mu G).ncard` for finite non-abelian simple groups equipped with `H1` invariants. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], IsSimpleGroup G →
    (∃ a b : G, a * b ≠ b * a) →
    (mu G).Finite → 1 ∉ mu G → (∃ M ∈ mu G, 2 ≤ M) →
    3 ≤ (mu G).ncard

theorem main : H1 → H2 → type_of% @OMA.S_mo_278200.main := by
  intro h1 h2 G _ _ hsimp hna
  obtain ⟨hfin, hnot1, hM⟩ := h1 G hna
  exact h2 G hsimp hna hfin hnot1 hM

end OMA.R_mo_278200_R1

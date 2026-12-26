import OMAStatements.S_mo_148854

/-!
# Infinite-Center Discharge for Infinite Non-Abelian `3`-Groups in mo-148854

Whenever `Subgroup.center G` is infinite, `H := Subgroup.center G` is itself an infinite abelian
subgroup of `G`, reducing `mo-148854` strictly to `3`-groups with `Finite (Subgroup.center G)`.
-/

namespace OMA.R_mo_148854_R1

/-- Every group with infinite center possesses an infinite abelian subgroup (`Subgroup.center G`). -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Infinite (Subgroup.center G) →
    ∃ H : Subgroup G, Infinite H ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a

/-- Existence of an infinite abelian subgroup in infinite non-abelian `3`-groups with finite center. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G], IsPGroup 3 G →
    Finite (Subgroup.center G) →
    (¬ ∀ a b : G, a * b = b * a) → (∃ g : G, 9 ≤ orderOf g) →
    ∃ H : Subgroup G, Infinite H ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a

theorem main : H1 → H2 → type_of% @OMA.S_mo_148854.main := by
  intro h1 h2 G _ _ hp hna hord
  by_cases hinf : Infinite (Subgroup.center G)
  · exact h1 G hinf
  · exact h2 G hp (not_infinite_iff_finite.mp hinf) hna hord

end OMA.R_mo_148854_R1

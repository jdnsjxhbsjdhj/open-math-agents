import OMAStatements.S_mo_208042

/-!
# Small Non-Representable Cubes (`N = 1, 2`) and Unboundedness Reduction for mo-208042

Both `1^3 = 1` and `2^3 = 8` cannot be expressed as a sum of three positive cubes (`a^3 + b^3 + c^3`),
and `{N : ℕ | ...}.Infinite` reduces cleanly to filter/set-free unboundedness for thresholds `3 ≤ M`.
-/

namespace OMA.R_mo_208042_R1

/-- Verification that `N = 1, 2` lie in the non-representable set and unboundedness implies `.Infinite`. -/
def H1 : Prop :=
  (¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = 1 ^ 3) ∧
  (¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = 2 ^ 3) ∧
  ((∀ M : ℕ, 3 ≤ M → ∃ N : ℕ, M ≤ N ∧
      ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = N ^ 3) →
    {N : ℕ | ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = N ^ 3}.Infinite)

/-- Unboundedness of `N ≥ 3` whose cube is not a sum of three positive cubes. -/
def H2 : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∃ N : ℕ, M ≤ N ∧
    ¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 3 + b ^ 3 + c ^ 3 = N ^ 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_208042.main := by
  rintro ⟨_, _, hinf⟩ h2
  exact hinf h2

end OMA.R_mo_208042_R1

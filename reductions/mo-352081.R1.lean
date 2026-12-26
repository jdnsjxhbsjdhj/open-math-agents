import OMAStatements.S_mo_352081

/-!
# Nonnegativity and Upper-Envelope Squeeze Reduction for the Tangent Partial Product (mo-352081)

Because `0 ≤ factor n` for all `n : ℕ`, every partial product `∏ n ∈ Finset.Icc 1 N, factor n` is
nonnegative, reducing convergence to `0` by the squeeze theorem to existence of a `0`-convergent
majorant `B : ℕ → ℝ` on `1 ≤ N`.
-/

namespace OMA.R_mo_352081_R1

open Filter OMA.S_mo_352081

/-- Nonnegativity of the partial products and squeeze criterion from a `0`-convergent upper bound. -/
def H1 : Prop :=
  (∀ N : ℕ, 0 ≤ ∏ n ∈ Finset.Icc 1 N, factor n) ∧
  ∀ B : ℕ → ℝ, Tendsto B atTop (nhds 0) →
    (∀ N : ℕ, 1 ≤ N → (∏ n ∈ Finset.Icc 1 N, factor n) ≤ B N) →
    Tendsto (fun N : ℕ => ∏ n ∈ Finset.Icc 1 N, factor n) atTop (nhds 0)

/-- Existence of a sequence `B : ℕ → ℝ` tending to `0` and majorizing the partial products for `1 ≤ N`. -/
def H2 : Prop :=
  ∃ B : ℕ → ℝ, Tendsto B atTop (nhds 0) ∧
    ∀ N : ℕ, 1 ≤ N → (∏ n ∈ Finset.Icc 1 N, factor n) ≤ B N

theorem main : H1 → H2 → type_of% @OMA.S_mo_352081.main := by
  rintro ⟨_, hsq⟩ ⟨B, hB0, hle⟩
  exact hsq B hB0 hle

end OMA.R_mo_352081_R1

import FormalConjectures.ErdosProblems.«244»

/-!
Separates integer bases `C ∈ ℕ` (`H1`, Romanoff's theorem) from non-integer real bases
`C > 1` (`H2`).
-/

namespace OMA.R_Erdos244_erdos_244_R2

/-- Integer bases `C = (m : ℝ)` with `1 < m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m →
    0 < { p + ⌊(m : ℝ) ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity

/-- Non-integer real bases `C > 1`. -/
def H2 : Prop :=
  ∀ C > (1 : ℝ), (∀ m : ℕ, (m : ℝ) ≠ C) →
    0 < { p + ⌊C ^ k⌋₊ | (p) (k) (_ : p.Prime) }.lowerDensity

theorem main : H1 → H2 → type_of% @Erdos244.erdos_244 := by
  intro h1 h2 C hC
  by_cases hint : ∃ m : ℕ, (m : ℝ) = C
  · obtain ⟨m, rfl⟩ := hint
    have hm : 1 < m := by exact_mod_cast hC
    exact h1 m hm
  · push Not at hint
    exact h2 C hC hint

end OMA.R_Erdos244_erdos_244_R2

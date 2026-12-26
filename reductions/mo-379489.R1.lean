import OMAStatements.S_mo_379489
import Mathlib

/-!
# Reduction of mo-379489 to Lusin extraction and compact Kakeya dimension by dimension

We prove the upper bound `dimH (kakeyaSet c) ≤ n` directly from `Real.dimH_univ_eq_finrank`,
and split the lower bound into:
- `H1`: Lusin extraction of a compact direction set `E ⊆ S^{n-1}` of positive surface measure
  on which an integrable choice `c` is continuous (for all `n ≥ 2`);
- `H2`: the planar Davies theorem (`n = 2`) for compact positive-measure continuous choices;
- `H3`: the three-dimensional Wang-Zahl theorem (`n = 3`) for compact positive-measure continuous choices;
- `H4`: the high-dimensional Kakeya dimension conjecture (`n ≥ 4`) for compact positive-measure continuous choices.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_379489_R1

open OMA.S_mo_379489 MeasureTheory
open scoped ENNReal

/-- Lusin extraction: an integrable choice of initial points is continuous on a compact
direction set of positive surface measure. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ c : Direction n → Space n,
    Integrable c (volume : Measure (Space n)).toSphere →
    ∃ E : Set (Direction n), IsCompact E ∧
      0 < (volume : Measure (Space n)).toSphere E ∧ ContinuousOn c E

/-- Planar Davies theorem (1971) on a compact positive-measure continuous family of segments. -/
def H2 : Prop :=
  ∀ (E : Set (Direction 2)) (c : Direction 2 → Space 2),
    IsCompact E → 0 < (volume : Measure (Space 2)).toSphere E → ContinuousOn c E →
    (2 : ℝ≥0∞) ≤ dimH {x : Space 2 | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space 2) = x}

/-- Three-dimensional Kakeya theorem (Wang-Zahl 2025) on a compact positive-measure continuous
family of segments. -/
def H3 : Prop :=
  ∀ (E : Set (Direction 3)) (c : Direction 3 → Space 3),
    IsCompact E → 0 < (volume : Measure (Space 3)).toSphere E → ContinuousOn c E →
    (3 : ℝ≥0∞) ≤ dimH {x : Space 3 | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space 3) = x}

/-- High-dimensional Kakeya dimension conjecture (`n ≥ 4`) on a compact positive-measure
continuous family of segments. -/
def H4 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (E : Set (Direction n)) (c : Direction n → Space n),
    IsCompact E → 0 < (volume : Measure (Space n)).toSphere E → ContinuousOn c E →
    (n : ℝ≥0∞) ≤ dimH {x : Space n | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = x}

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_379489.main := by
  intro h1 h2 h3 h4 n hn c hc
  apply le_antisymm
  · calc dimH (kakeyaSet c)
        ≤ dimH (Set.univ : Set (Space n)) := dimH_mono (Set.subset_univ _)
      _ = (Module.finrank ℝ (Space n) : ℝ≥0∞) := Real.dimH_univ_eq_finrank (Space n)
      _ = (n : ℝ≥0∞) := by simp [Space]
  · obtain ⟨E, hEc, hEpos, hcont⟩ := h1 n hn c hc
    have hsub :
        {x : Space n | ∃ ω ∈ E, ∃ t ∈ Set.Icc (0 : ℝ) 1, c ω + t • (ω : Space n) = x} ⊆
          kakeyaSet c := by
      rintro x ⟨ω, _, t, ht, rfl⟩
      exact ⟨(ω, ⟨t, ht⟩), rfl⟩
    refine le_trans ?_ (dimH_mono hsub)
    by_cases h2n : n = 2
    · subst h2n
      simpa using h2 E c hEc hEpos hcont
    · by_cases h3n : n = 3
      · subst h3n
        simpa using h3 E c hEc hEpos hcont
      · exact h4 n (by omega) E c hEc hEpos hcont

end OMA.R_mo_379489_R1

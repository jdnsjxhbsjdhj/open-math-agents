import OMAStatements.S_mo_294500
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction of Fourier restriction equivalence for curved hypersurfaces

We decompose `OMA.S_mo_294500.main` into four regimes:
- `H1`: the trivial endpoint `p = 1` for every compact curved hypersurface.
- `H2`: the Knapp scaling necessary condition (covering also `n = 1` with `p > 1`,
  `p = ∞`, and `q = ∞`).
- `H3`: the stationary-phase decay necessary condition `p < 2n / (n + 1)` for `n ≥ 2`.
- `H4`: the equivalence inside the conjectured Fourier restriction range.
-/

namespace OMA.R_mo_294500_R1

open OMA.S_mo_294500 MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

private lemma sphere_curvedHypersurface (n : ℕ) (hn : 1 ≤ n) :
    CurvedHypersurface (Metric.sphere (0 : Space n) 1) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩, isCompact_sphere 0 1, ?_⟩
  · simp
  · intro x hx
    have hxn : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    let F : Space n → ℝ := fun y => ‖y‖ ^ 2 - 1
    have hF_deriv : fderiv ℝ F = ⇑((2 : ℝ) • innerSL ℝ (E := Space n)) := by
      ext y v
      change fderiv ℝ (fun z : Space n => ‖z‖ ^ 2 - 1) y v = _
      rw [fderiv_sub_const, fderiv_norm_sq_apply]
      simp
    have hF_hess : fderiv ℝ (fderiv ℝ F) x = (2 : ℝ) • innerSL ℝ (E := Space n) := by
      rw [hF_deriv]
      exact ContinuousLinearMap.fderiv ((2 : ℝ) • innerSL ℝ (E := Space n))
    refine ⟨Set.univ, F, fun _ => (1 : ℝ), isOpen_univ, trivial, ?_, contDiffOn_const, ?_, ?_, ?_⟩
    · exact ((contDiff_id.norm_sq ℝ).sub contDiff_const).contDiffOn
    · intro y _
      simp only [Metric.mem_sphere, dist_zero_right, F]
      constructor
      · intro hy
        exact ⟨by rw [hy]; norm_num, zero_le_one⟩
      · rintro ⟨hy, _⟩
        nlinarith [norm_nonneg y]
    · refine ⟨?_, ?_⟩
      · intro h0
        have hval := congrArg (fun L : Space n →L[ℝ] ℝ => L x) h0
        rw [hF_deriv] at hval
        simp at hval
        rw [hval, norm_zero] at hxn
        norm_num at hxn
      · intro v hv hrad
        have hvv := hrad v hv
        rw [hF_hess] at hvv
        simp at hvv
        change inner ℝ v v = 0 at hvv
        exact inner_self_eq_zero.mp hvv
    · intro h10
      norm_num at h10

/-- Endpoint `p = 1`: every compact curved hypersurface satisfies the `L^1 → L^q`
Fourier restriction estimate for every `1 ≤ q ≤ ∞`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ q : ℝ≥0∞, 1 ≤ q →
    ∀ S : Set (Space n), CurvedHypersurface S → RestrictionEstimate 1 q S

/-- Knapp scaling failure (including `n = 1` with `p > 1`, `p = ∞`, and `q = ∞`). -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ p q : ℝ≥0∞, 1 < p → 1 ≤ q →
    ((n : ℝ≥0∞) - 1) * q⁻¹ < ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) →
    ∀ S : Set (Space n), CurvedHypersurface S → ¬ RestrictionEstimate p q S

/-- Stationary-phase decay failure for `n ≥ 2` and `p ≥ 2n / (n + 1)`. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p q : ℝ≥0∞, (2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1) ≤ p → 1 ≤ q →
    ∀ S : Set (Space n), CurvedHypersurface S → ¬ RestrictionEstimate p q S

/-- Equivalence inside the conjectured Fourier restriction range. -/
def H4 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ p q : ℝ≥0∞, 1 < p → p < (2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1) →
    1 ≤ q → ((n : ℝ≥0∞) + 1) * (1 - p⁻¹) ≤ ((n : ℝ≥0∞) - 1) * q⁻¹ →
    ∀ S : Set (Space n), CurvedHypersurface S →
      (RestrictionEstimate p q S ↔ RestrictionEstimate p q (Metric.sphere (0 : Space n) 1))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_294500.main := by
  intro h1 h2 h3 h4 n hn p q hp hq S hS
  have hSph : CurvedHypersurface (Metric.sphere (0 : Space n) 1) :=
    sphere_curvedHypersurface n hn
  rcases eq_or_lt_of_le hp with rfl | hp1
  · exact ⟨fun _ => h1 n hn q hq _ hSph, fun _ => h1 n hn q hq S hS⟩
  · by_cases hknapp : ((n : ℝ≥0∞) - 1) * q⁻¹ < ((n : ℝ≥0∞) + 1) * (1 - p⁻¹)
    · exact ⟨fun h => absurd h (h2 n hn p q hp1 hq hknapp S hS),
             fun h => absurd h (h2 n hn p q hp1 hq hknapp _ hSph)⟩
    · push Not at hknapp
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn1 : n = 1 := by omega
        subst hn1
        have hp_inv_lt : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp1
        simp at hknapp
        exact (tsub_pos_of_lt hp_inv_lt).ne' hknapp
      by_cases hdec : (2 * (n : ℝ≥0∞)) / ((n : ℝ≥0∞) + 1) ≤ p
      · exact ⟨fun h => absurd h (h3 n hn2 p q hdec hq S hS),
               fun h => absurd h (h3 n hn2 p q hdec hq _ hSph)⟩
      · push Not at hdec
        exact h4 n hn2 p q hp1 hdec hq hknapp S hS

end OMA.R_mo_294500_R1

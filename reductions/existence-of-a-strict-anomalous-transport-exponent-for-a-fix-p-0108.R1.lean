import OMAStatements.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
import Mathlib

/-!
Reduction of `existence-of-a-strict-anomalous-transport-exponent-for-a-fix-p-0108`
by proving nonnegativity of the position probabilities and the second moment,
then decomposing the conjecture into its three independent mathematical components:
* `H1`: existence of the transport exponent limit `β₂ = lim log M₂(T) / (2 log T)`;
* `H2`: strict positivity `0 < β₂` (delocalization / non-logarithmic spreading);
* `H3`: strict sub-ballisticity `β₂ < 1` (exclusion of ballistic transport).
-/

namespace OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1

open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108

private lemma probAt_nonneg (t : ℕ) (x : ℤ) : 0 ≤ probAt t x := by
  unfold probAt
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private lemma moment2_nonneg (T : ℕ) : 0 ≤ moment2 T := by
  unfold moment2
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ => ?_)
  exact tsum_nonneg fun x => mul_nonneg (sq_nonneg _) (probAt_nonneg t x)

/-- Existence of the anomalous transport exponent limit. -/
def H1 : Prop :=
  ∃ β₂ : ℝ,
    Filter.Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ)))
      Filter.atTop (nhds β₂)

/-- Strict positivity of any limiting transport exponent (delocalization). -/
def H2 : Prop :=
  ∀ β₂ : ℝ,
    Filter.Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ)))
      Filter.atTop (nhds β₂) →
    0 < β₂

/-- Strict sub-ballisticity of any limiting transport exponent. -/
def H3 : Prop :=
  ∀ β₂ : ℝ,
    Filter.Tendsto (fun T : ℕ => Real.log (moment2 T) / (2 * Real.log (T : ℝ)))
      Filter.atTop (nhds β₂) →
    β₂ < 1

theorem main :
    H1 → H2 → H3 →
      type_of% @OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108.main := by
  intro ⟨β₂, hlim⟩ h2 h3
  have _ := moment2_nonneg
  exact ⟨β₂, h2 β₂ hlim, h3 β₂ hlim, hlim⟩

end OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1

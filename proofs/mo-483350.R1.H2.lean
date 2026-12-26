import OMAReductions.R_mo_483350_R1
import Mathlib.Probability.StrongLaw
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The indicators of upward steps are independent and have a common Bernoulli
law with mean `p`. The strong law makes the number of upward steps grow
faster than half the elapsed time.
-/

namespace Mo483350Drift

open OMA.S_mo_483350 Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private theorem biased_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (step : ℕ → Ω → ℤ) (p : ℝ≥0∞) (hp : 1 / 2 < p) (hp' : p < 1)
    (hmeas : ∀ j, Measurable (step j)) (hindep : iIndepFun step μ)
    (hsign : ∀ j, ∀ᵐ ω ∂μ, step j ω = 1 ∨ step j ω = -1)
    (hfreq : ∀ j, μ {ω | step j ω = 1} = p) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => position step n ω) atTop atTop := by
  classical
  let A (j : ℕ) : Set Ω := {ω | step j ω = 1}
  let bit (z : ℤ) : ℝ := if z = 1 then 1 else 0
  let X (j : ℕ) : Ω → ℝ := bit ∘ step j
  have hA (j : ℕ) : MeasurableSet (A j) :=
    (hmeas j) (measurableSet_singleton (1 : ℤ))
  have hm (j : ℕ) : Measurable (X j) := (measurable_of_countable bit).comp (hmeas j)
  have hXin (j : ℕ) : X j = (A j).indicator (fun _ => (1 : ℝ)) := by
    funext ω
    by_cases h : step j ω = 1 <;> simp [X, bit, A, h, Set.indicator]
  have hfelt (j : ℕ) : Integrable (X j) μ := by
    rw [hXin]
    exact (integrable_const 1).indicator (hA j)
  have hpre (j : ℕ) (s : Set ℝ) :
      X j ⁻¹' s = (if 1 ∈ s then A j else ∅) ∪ (if 0 ∈ s then (A j)ᶜ else ∅) := by
    ext ω
    by_cases h : step j ω = 1 <;> by_cases h1 : (1 : ℝ) ∈ s <;>
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [X, bit, A, h, h1, h0]
  have hprob (j : ℕ) : μ (A j) = p := hfreq j
  have hprob_neg (j : ℕ) : μ (A j)ᶜ = 1 - p := by
    rw [measure_compl (hA j) (measure_ne_top μ _), hprob, measure_univ]
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) μ μ := by
    refine ⟨(hm j).aemeasurable, (hm 0).aemeasurable, ?_⟩
    ext1 s hs
    rw [Measure.map_apply (hm j) hs, Measure.map_apply (hm 0) hs, hpre, hpre]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [h1, h0, hprob, hprob_neg]
  have hindepX : iIndepFun X μ :=
    hindep.comp (fun _ => bit) (fun _ => measurable_of_countable bit)
  have mean : (∫ ω, X 0 ω ∂μ) = p.toReal := by
    rw [hXin]
    change (∫ ω, (A 0).indicator (1 : Ω → ℝ) ω ∂μ) = p.toReal
    rw [integral_indicator_one (hA 0), measureReal_def, hprob]
  have hreal : (1 / 2 : ℝ) < p.toReal := by
    have h := (ENNReal.toReal_lt_toReal (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞)
      (hp'.trans_le le_top).ne).2 hp
    simpa using h
  have signs : ∀ᵐ ω ∂μ, ∀ j, step j ω = 1 ∨ step j ω = -1 := ae_all_iff.2 hsign
  have hlaw := strong_law_ae_real X (hfelt 0) (fun _ _ hij => hindepX.indepFun hij) hident
  filter_upwards [signs, hlaw] with ω hsignω hlimit
  rw [mean] at hlimit
  let c : ℝ := (p.toReal - 1 / 2) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hnear : ∀ᶠ n : ℕ in atTop, 1 / 2 + c < (∑ j ∈ Finset.range n, X j ω) / n :=
    hlimit.eventually (Ioi_mem_nhds (show 1 / 2 + c < p.toReal by dsimp [c]; linarith))
  have hsum (n : ℕ) : (position step n ω : ℝ) = 2 * ∑ j ∈ Finset.range n, X j ω - n := by
    unfold position
    push_cast
    calc
      _ = ∑ j ∈ Finset.range n, (2 * X j ω - 1) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases hsignω j with h | h <;> norm_num [X, bit, h]
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.mul_sum]
  have grow : Tendsto (fun n : ℕ => 2 * c * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (show 0 < 2 * c by positivity) tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro z
  filter_upwards [hnear, eventually_gt_atTop 0, (tendsto_atTop.1 grow) (z : ℝ)] with n hn hn' hz
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn'
  have hl := (lt_div_iff₀ hnR).1 hn
  have hfinal : (z : ℝ) ≤ (position step n ω : ℝ) := by rw [hsum]; linarith
  exact_mod_cast hfinal

theorem canonical_drift : OMA.R_mo_483350_R1.H2 := by
  intro μ _ p hp hp' hindep hsign hfreq
  exact biased_drift μ (fun j (w : ℕ → ℤ) => w j) p hp hp'
    (fun j => measurable_pi_apply j) hindep hsign hfreq

end Mo483350Drift

theorem OMA.solution : OMA.R_mo_483350_R1.H2 := Mo483350Drift.canonical_drift

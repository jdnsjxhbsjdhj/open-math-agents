import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1

/-!
Collatz-inspired physical-block criterion for the orthogonal complement
of the one-field vacuum sector. Credit: @ilakkmanoharan.
Builds on @William7743's bounded-real-time criterion and its lemmas
YMTime.correlation_cos and YMTime.total_mass. This is a conditional
reduction, not a Yang-Mills gap proof.
H1 is the open, uniform Euclidean half-contraction estimate, with a
physical block length independent of the state. H2 is a separate
finite-positive-measure Fourier averaging lemma.
-/

namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ τ : ℝ, 0 < τ ∧ ∀ v : T.H.carrier,
      (∀ (l : T.labels.carrier) (f : TestFunction),
        inner ℂ (T.theory.fields.field l f T.theory.fields.vacuum).1 v = 0) →
      inner ℂ T.theory.fields.vacuum.1 v = 0 →
      ∀ n : ℕ,
        (∫ p, Real.exp (-((n+1 : ℕ) : ℝ) * τ * |time p|)
          ∂(T.theory.energyMomentum.diagonal v)) ≤
          (1/2 : ℝ) * (∫ p, Real.exp (-(n : ℝ)*τ*|time p|)
            ∂(T.theory.energyMomentum.diagonal v))

def H2 : Prop :=
  ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (s : ℝ), 0 < s →
    (∫ p, Real.exp (-s * |time p|) ∂μ) ≤ μ.real Set.univ / 16 →
    ∃ t ∈ Set.Icc (0 : ℝ) (8*s),
      (∫ p, Real.cos (time p * t) ∂μ) ≤ μ.real Set.univ / 2

/-- Reuse the real contraction induction audited in LemmaPilot #72. -/
theorem real_block_bound (F : ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (step : ∀ n, F (n+1) ≤ q*F n) :
    ∀ n, F n ≤ F 0*q^n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      F (n+1) ≤ q*F n := step n
      _ ≤ q*(F 0*q^n) := mul_le_mul_of_nonneg_left ih hq
      _ = F 0*q^(n+1) := by rw [pow_succ]; ring

/-- No new physical assertion in the reassembly. -/
theorem main : H1 → H2 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 g C order T hn hg hreg hord hp hcurv hstress
  obtain ⟨τ, hτ, hstep⟩ := h1 g C order T hn hg hreg hord hp hcurv hstress
  refine ⟨8*(4*τ), by positivity, ?_⟩
  intro v hv h0
  let μ := T.theory.energyMomentum.diagonal v
  haveI : IsFiniteMeasure μ := T.theory.energyMomentum.finite v
  let F (n : ℕ) : ℝ := ∫ p, Real.exp (-(n : ℝ)*τ*|time p|) ∂μ
  have hrec : ∀ n, F (n+1) ≤ (1/2 : ℝ)*F n := hstep v hv h0
  have hz : F 0 = μ.real Set.univ := by
    simp [F, integral_const, smul_eq_mul]
  have h4 := real_block_bound F (1/2) (by norm_num) hrec 4
  rw [hz] at h4
  have hsmall : (∫ p, Real.exp (-(4*τ)*|time p|) ∂μ) ≤ μ.real Set.univ / 16 := by
    change (∫ p, Real.exp (-(4*τ)*|time p|) ∂μ) ≤ _
    have heq : F 4 = ∫ p, Real.exp (-(4*τ)*|time p|) ∂μ := by
      simp [F, neg_mul]
    calc
      (∫ p, Real.exp (-(4*τ)*|time p|) ∂μ) = F 4 := heq.symm
      _ ≤ μ.real Set.univ * (1/2 : ℝ)^4 := h4
      _ = μ.real Set.univ / 16 := by ring
  obtain ⟨t, ht, hcos⟩ := h2 μ (4*τ) (by positivity) hsmall
  refine ⟨t, ht, ?_⟩
  rw [YMTime.correlation_cos T.theory hp.reconstruction.wightman.w0,
      ← YMTime.total_mass T.theory v]
  exact hcos

end
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H2_R1

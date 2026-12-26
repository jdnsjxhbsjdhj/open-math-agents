import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1

/-!
Uniform raw one-field Laplace decay yields the centered one-field real-time
criterion. Credit: @ilakkmanoharan, adapting @William7743's real-time
criterion (especially the local version of YMTime.away_of_orthogonal).
The physical input H1 is open. H2 is a finite-measure scalar lemma,
not a physical mass-gap axiom. No assumption of global spectral gap.
-/
namespace OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

noncomputable section

def H1 : Prop :=
  ∀ (g : GaugeGroup) (C : WilsonFamily g) (order : ℕ → ℕ) (T : Hierarchy C),
    1 ≤ g.n → g.IsSimple → WilsonRegularity C → StrictMono order →
    T.Properties order → HasCurvatureFieldContent T → HasTranslationStressTensor T →
    ∃ (a τ q : ℝ), 0 < a ∧ 0 < τ ∧ 0 ≤ q ∧ q < Real.exp (-τ*a) ∧
      ∀ (l : T.labels.carrier) (f : TestFunction),
        ∃ A : ℝ, ∀ n : ℕ,
          (∫ p in {p : Spacetime | 0 < time p},
            Real.exp (-(n : ℝ)*τ*time p)
              ∂(T.theory.energyMomentum.diagonal
                (T.theory.fields.field l f T.theory.fields.vacuum).1)) ≤ A*q^n

def H2 : Prop :=
  ∀ (μ : Measure Spacetime) [IsFiniteMeasure μ] (a τ q A : ℝ),
    0 < a → 0 < τ → 0 ≤ q → q < Real.exp (-τ*a) →
    (∀ n : ℕ, (∫ p in {p : Spacetime | 0 < time p},
      Real.exp (-(n : ℝ)*τ*time p) ∂μ) ≤ A*q^n) →
    μ {p : Spacetime | 0 < time p ∧ time p < a} = 0

theorem local_away {H : YangMills.HilbertSpace} {L : FieldLabels} (W : WightmanTheory H L) (hw : W.W0) (a : ℝ)
    (v : H.carrier)
    (hgap : W.energyMomentum.projection {p | 0 < time p ∧ time p < a} v = 0) (hv : inner ℂ W.fields.vacuum.1 v = 0) :
    ∀ᵐ p ∂(W.energyMomentum.diagonal v), a ≤ time p := by
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hs : Continuous spatial := by unfold spatial; fun_prop
  have hfc : MeasurableSet forwardConeᶜ :=
    (isClosed_le (continuous_norm.comp hs) ht).isOpen_compl.measurableSet
  have hb : MeasurableSet {p | 0 < time p ∧ time p < a} :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  have hz : W.energyMomentum.diagonal v {0} = 0 := by
    apply YMTime.diagonal_null W v (measurableSet_singleton _)
    obtain ⟨c, hc⟩ := YMTime.projected_vacuum W hw v
    rw [← hc, inner_smul_right, ← inner_conj_symm, hv, map_zero, mul_zero]
  have hf : W.energyMomentum.diagonal v forwardConeᶜ = 0 := by
    apply YMTime.diagonal_null W v hfc
    rw [hw.positiveEnergy, zero_apply, inner_zero_right]
  have hg : W.energyMomentum.diagonal v {p | 0 < time p ∧ time p < a} = 0 := by
    apply YMTime.diagonal_null W v hb
    rw [hgap, inner_zero_right]
  apply ae_iff.mpr
  refine measure_mono_null ?_ (measure_union_null hz (measure_union_null hf hg))
  intro p hp
  have hlt : time p < a := lt_of_not_ge hp
  by_cases h : p ∈ forwardCone
  · by_cases hpos : 0 < time p
    · exact Or.inr (Or.inr ⟨hpos, hlt⟩)
    left
    change ‖spatial p‖ ≤ time p at h
    have ht0 : time p = 0 := le_antisymm (not_lt.mp hpos) ((norm_nonneg _).trans h)
    have hs0 := norm_le_zero_iff.mp (h.trans ht0.le)
    change p = 0
    ext i
    fin_cases i
    · exact congr_fun (congr_arg WithLp.ofLp hs0) 0
    · exact congr_fun (congr_arg WithLp.ofLp hs0) 1
    · exact congr_fun (congr_arg WithLp.ofLp hs0) 2
    · exact ht0
  · exact Or.inr (Or.inl h)

/-- The one-field estimate extends linearly only after every generator's
band projection has been proved zero. No assumed uniform norm of coefficients. -/
theorem main : H1 → H2 →
    OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 g C order T hn hg hreg hord hp hcurv hstress
  obtain ⟨a, τ, q, ha, hτ, hq, hqa, hdecay⟩ :=
    h1 g C order T hn hg hreg hord hp hcurv hstress
  let E := T.theory.energyMomentum
  let B : Set Spacetime := {p | 0 < time p ∧ time p < a}
  let P := E.projection B
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  have hm : MeasurableSet B :=
    (measurableSet_lt measurable_const ht.measurable).inter
      (measurableSet_lt ht.measurable measurable_const)
  have hw := hp.reconstruction.wightman
  have hadj (x y : T.H.carrier) : inner ℂ (P x) y = inner ℂ x (P y) := by
    simpa only [P, E.selfAdjoint hm] using P.adjoint_inner_left y x
  have hPfix (w : T.H.carrier) : P (P w) = P w := by
    change (E.projection B) ((E.projection B) w) = E.projection B w
    rw [← ContinuousLinearMap.comp_apply, E.intersection hm hm, inter_self]
  have hPvac : P T.theory.fields.vacuum.1 = 0 := by
    have horth := (YMTime.low_support T.theory hw a
      (P T.theory.fields.vacuum.1) (hPfix _)).1
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [hadj, hPfix]
    exact horth
  have hgen (l : T.labels.carrier) (f : TestFunction) :
      P (T.theory.fields.field l f T.theory.fields.vacuum).1 = 0 := by
    let w := (T.theory.fields.field l f T.theory.fields.vacuum).1
    obtain ⟨A, hA⟩ := hdecay l f
    have hμ : E.diagonal w B = 0 := h2 (E.diagonal w) a τ q A ha hτ hq hqa hA
    change P w = 0
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [hadj, hPfix]
    change inner ℂ w (E.projection B w) = 0
    rw [← E.diagonalIdentity hm w]
    simp [measureReal_def, hμ]
  let U := Submodule.span ℂ (Set.range fun z : T.labels.carrier × TestFunction =>
    (T.theory.fields.field z.1 z.2 T.theory.fields.vacuum).1)
  have hker : U ≤ P.toLinearMap.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l, f⟩, rfl⟩
    exact hgen l f
  refine ⟨4/a, by positivity, ?_⟩
  intro u hu v
  have hPu : P u = 0 := hker hu
  have hPv : P v = 0 := by
    simp [v, map_sub, hPu, hPvac]
  have horth : inner ℂ T.theory.fields.vacuum.1 v = 0 := by
    simp [v, inner_self_eq_norm_sq_to_K, hw.w1.domain.normalizedVacuum]
  obtain ⟨t, ht', hc⟩ := YMTime.cosine_escape _ a ha
    (local_away T.theory hw.w0 a v hPv horth)
  rw [YMTime.total_mass] at hc
  exact ⟨t, ht', (YMTime.correlation_cos T.theory hw.w0 v t).le.trans hc⟩

end
end OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1

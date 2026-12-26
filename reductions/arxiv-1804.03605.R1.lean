-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_1804_03605

namespace OMA.R_arxiv_1804_03605_R1

open MeasureTheory
open scoped ENNReal

/-- The two exact Strichartz / Tomas-Stein / Foschi `L²` endpoints:
`(d = 1, p = 2, q = 6)` and `(d = 2, p = 2, q = 4)`. -/
def H1 : Prop :=
  (∀ [Fact (1 ≤ (6 : ℝ≥0∞))],
    ∃ E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) →L[ℂ]
        Lp ℂ 6 (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 1))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℂ,
        (fun z => E (f.toLp 2 volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f) ∧
  (∀ [Fact (1 ≤ (4 : ℝ≥0∞))],
    ∃ E : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
        Lp ℂ 4 (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ,
        (fun z => E (f.toLp 2 volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f)

/-- The remaining open Stein paraboloid extension range (`p ≠ 1`, excluding the two exact
`L²` Strichartz endpoints `(d = 1, p = 2, q = 6)` and `(d = 2, p = 2, q = 4)`). -/
def H2 : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (p p' q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)],
    ENNReal.HolderConjugate p p' → (d : ℝ≥0∞) * q = ((d : ℝ≥0∞) + 2) * p' → p < q →
    p ≠ 1 → ¬ (d = 1 ∧ p = 2 ∧ q = 6) → ¬ (d = 2 ∧ p = 2 ∧ q = 4) →
    ∃ E : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ q (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        (fun z => E (f.toLp p volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f

section EndpointOne

lemma norm_phase_paraboloid {d : ℕ}
    (z : ℝ × EuclideanSpace ℝ (Fin d)) (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ))‖ = 1 := by
  rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]

lemma integrable_phase_mul {d : ℕ}
    (g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ)
      volume := by
  have hg : Integrable (fun ξ => g ξ) volume := L1.integrable_coeFn g
  have hcont : Continuous
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ))) := by
    fun_prop
  refine hg.norm.mono' (hcont.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with ξ
  rw [norm_mul, norm_phase_paraboloid, one_mul]

lemma continuous_extension_raw {d : ℕ}
    (g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
      ∫ ξ, Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ) := by
  have hg : Integrable (fun ξ => g ξ) volume := L1.integrable_coeFn g
  refine continuous_of_dominated (bound := fun ξ => ‖g ξ‖) ?_ ?_ hg.norm ?_
  · intro z
    exact (integrable_phase_mul g z).aestronglyMeasurable
  · intro z
    filter_upwards with ξ
    rw [norm_mul, norm_phase_paraboloid, one_mul]
  · filter_upwards with ξ
    fun_prop

lemma norm_extension_raw_le {d : ℕ}
    (g : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (z : ℝ × EuclideanSpace ℝ (Fin d)) :
    ‖∫ ξ, Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ‖ ≤ ‖g‖ := by
  calc
    ‖∫ ξ, Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ‖
        ≤ ∫ ξ, ‖Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ‖ :=
          norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖g ξ‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
          dsimp only
          rw [norm_mul, norm_phase_paraboloid, one_mul]
    _ = ‖g‖ := (L1.norm_eq_integral_norm g).symm

lemma exists_extension_p_one (d : ℕ) :
    ∃ E : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ ⊤ (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))),
      ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ,
        (fun z => E (f.toLp 1 volume) z) =ᵐ[volume]
          OMA.S_arxiv_1804_03605.paraboloidExtension f := by
  let Eraw : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      (ℝ × EuclideanSpace ℝ (Fin d)) → ℂ :=
    fun g z =>
      ∫ ξ, Complex.exp (Complex.I * ((z.1 * ‖ξ‖ ^ 2 + inner ℝ z.2 ξ : ℝ) : ℂ)) * g ξ
  have hmem : ∀ g, MemLp (Eraw g) ⊤ volume := fun g =>
    memLp_top_of_bound (continuous_extension_raw g).aestronglyMeasurable ‖g‖
      (Filter.Eventually.of_forall (norm_extension_raw_le g))
  let toFun : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) →
      Lp ℂ ⊤ (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    fun g => (hmem g).toLp (Eraw g)
  let L : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ[ℂ]
      Lp ℂ ⊤ (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    { toFun := toFun
      map_add' := fun g₁ g₂ => by
        apply Lp.ext
        filter_upwards [(hmem (g₁ + g₂)).coeFn_toLp, Lp.coeFn_add (toFun g₁) (toFun g₂),
          (hmem g₁).coeFn_toLp, (hmem g₂).coeFn_toLp] with z h12 hadd h1 h2
        rw [h12, hadd, Pi.add_apply, h1, h2]
        dsimp only [Eraw]
        rw [← integral_add (integrable_phase_mul g₁ z) (integrable_phase_mul g₂ z)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with ξ hξ
        rw [hξ, Pi.add_apply, mul_add]
      map_smul' := fun c g => by
        apply Lp.ext
        filter_upwards [(hmem (c • g)).coeFn_toLp, Lp.coeFn_smul c (toFun g),
          (hmem g).coeFn_toLp] with z hcg hsmul hg
        rw [RingHom.id_apply, hcg, hsmul, Pi.smul_apply, hg, smul_eq_mul]
        dsimp only [Eraw]
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with ξ hξ
        rw [hξ, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  let E : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ ⊤ (volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))) :=
    L.mkContinuous 1 fun g => by
      rw [one_mul]
      change ‖(hmem g).toLp (Eraw g)‖ ≤ ‖g‖
      rw [Lp.norm_toLp (Eraw g) (hmem g), eLpNorm_exponent_top]
      have hle : eLpNormEssSup (Eraw g) volume ≤ ENNReal.ofReal ‖g‖ :=
        eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall (norm_extension_raw_le g))
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
        (le_of_eq (ENNReal.toReal_ofReal (norm_nonneg g)))
  refine ⟨E, fun f => ?_⟩
  filter_upwards [(hmem (f.toLp 1 volume)).coeFn_toLp] with z hz
  rw [show E (f.toLp 1 volume) = (hmem (f.toLp 1 volume)).toLp (Eraw (f.toLp 1 volume)) from rfl]
  rw [hz]
  dsimp only [Eraw, OMA.S_arxiv_1804_03605.paraboloidExtension]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 1 volume] with ξ hξ
  rw [hξ]

lemma eq_top_of_holderConjugate_one {p' : ℝ≥0∞} (h : ENNReal.HolderConjugate 1 p') :
    p' = ⊤ := by
  have hinv : (1 : ℝ≥0∞)⁻¹ + p'⁻¹ = 1 := by
    simpa using h.inv_add_inv_eq_inv
  rw [inv_one] at hinv
  have hp'inv : p'⁻¹ = 0 := by
    have hadd : (1 : ℝ≥0∞) + p'⁻¹ = 1 + 0 := by simpa using hinv
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp hadd
  exact ENNReal.inv_eq_zero.mp hp'inv

lemma eq_top_of_scaling_top {d : ℕ} (hd : 1 ≤ d) {q : ℝ≥0∞}
    (hscale : (d : ℝ≥0∞) * q = ((d : ℝ≥0∞) + 2) * ⊤) : q = ⊤ := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show d ≠ 0 by omega)
  have hd2 : (d : ℝ≥0∞) + 2 ≠ 0 := by simp
  rw [ENNReal.mul_top hd2] at hscale
  by_contra hq
  have hlt : (d : ℝ≥0∞) * q < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top d) (lt_top_iff_ne_top.mpr hq)
  rw [hscale] at hlt
  exact lt_irrefl ⊤ hlt

end EndpointOne

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1804_03605.main := by
  intro h1 h2 d hd p p' q hp hq hconj hscale hlt
  by_cases hp1 : p = 1
  · subst hp1
    have hp'top : p' = ⊤ := eq_top_of_holderConjugate_one hconj
    rw [hp'top] at hscale
    have hqtop : q = ⊤ := eq_top_of_scaling_top hd hscale
    subst hqtop
    exact exists_extension_p_one d
  · by_cases hcase1 : d = 1 ∧ p = 2 ∧ q = 6
    · rcases hcase1 with ⟨rfl, rfl, rfl⟩
      exact h1.1
    · by_cases hcase2 : d = 2 ∧ p = 2 ∧ q = 4
      · rcases hcase2 with ⟨rfl, rfl, rfl⟩
        exact h1.2
      · exact h2 d hd p p' q hconj hscale hlt hp1 hcase1 hcase2

end OMA.R_arxiv_1804_03605_R1

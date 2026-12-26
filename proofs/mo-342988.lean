import OMAStatements.S_mo_342988

namespace OMA.P_mo_342988

open MeasureTheory ProbabilityTheory OMA.S_mo_342988
open scoped ENNReal

private theorem measurable_sqDist {α : Type*} [MeasurableSpace α] {n : ℕ}
    {a b : α → Vec n} (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => sqDist (a x) (b x)) := by
  unfold sqDist
  exact Finset.measurable_fun_sum _ fun i _ =>
    (((measurable_pi_apply i).comp ha).sub ((measurable_pi_apply i).comp hb)).pow_const 2

private theorem sqDist_nonneg {n : ℕ} (a b : Vec n) : 0 ≤ sqDist a b :=
  Finset.sum_nonneg fun i _ => sq_nonneg (a i - b i)

private theorem integral_shifted_square {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {e : Ω → ℝ}
    (hsecond : MemLp e 2 μ) (hcenter : (∫ ω, e ω ∂μ) = 0) (d : ℝ) :
    (∫ ω, (d - e ω) ^ 2 ∂μ) = d ^ 2 + ∫ ω, e ω ^ 2 ∂μ := by
  have hcross : Integrable (fun ω => (2 * d) * e ω) μ :=
    (hsecond.integrable (by norm_num)).const_mul _
  have hpoint (ω : Ω) : (d - e ω) ^ 2 = d ^ 2 - (2 * d) * e ω + e ω ^ 2 := by
    ring
  have hsub : Integrable (fun ω => d ^ 2 - (2 * d) * e ω) μ :=
    (integrable_const (d ^ 2)).sub hcross
  simp_rw [hpoint]
  rw [integral_add hsub hsecond.integrable_sq,
    integral_sub (integrable_const (d ^ 2)) hcross, integral_const_mul, hcenter]
  simp

private theorem lintegral_shifted_sqDist {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {ε : Ω → Vec n}
    (hsecond : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcenter : ∀ i, (∫ ω, ε ω i ∂μ) = 0) (a b : Vec n) :
    (∫⁻ ω, ENNReal.ofReal (sqDist a (b + ε ω)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) + ENNReal.ofReal (sqDist a b) := by
  have hpoint (ω : Ω) (i : Fin n) :
      (a i - (b + ε ω) i) ^ 2 = ((a i - b i) - ε ω i) ^ 2 := by
    change (a i - (b i + ε ω i)) ^ 2 = _
    ring
  have hshift (i : Fin n) :
      Integrable (fun ω => (a i - (b + ε ω) i) ^ 2) μ := by
    simp_rw [hpoint]
    exact ((memLp_const (a i - b i)).sub (hsecond i)).integrable_sq
  have hnoise (i : Fin n) :
      Integrable (fun ω => (ε ω i - (0 : Vec n) i) ^ 2) μ := by
    simpa only [Pi.zero_apply, sub_zero] using (hsecond i).integrable_sq
  have hshiftSum : Integrable (fun ω => sqDist a (b + ε ω)) μ :=
    integrable_finsetSum _ fun i _ => hshift i
  have hnoiseSum : Integrable (fun ω => sqDist (ε ω) 0) μ :=
    integrable_finsetSum _ fun i _ => hnoise i
  rw [← ofReal_integral_eq_lintegral_ofReal hshiftSum
        (Filter.Eventually.of_forall fun ω => sqDist_nonneg a (b + ε ω)),
      ← ofReal_integral_eq_lintegral_ofReal hnoiseSum
        (Filter.Eventually.of_forall fun ω => sqDist_nonneg (ε ω) 0),
      ← ENNReal.ofReal_add (integral_nonneg fun ω => sqDist_nonneg (ε ω) 0)
        (sqDist_nonneg a b)]
  congr 1
  unfold sqDist
  rw [integral_finsetSum _ (fun i _ => hshift i),
    integral_finsetSum _ (fun i _ => hnoise i)]
  simp_rw [hpoint, Pi.zero_apply, sub_zero, integral_shifted_square (hsecond _) (hcenter _),
    Finset.sum_add_distrib]
  exact add_comm _ _

private theorem risk_eq_source {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {m n : ℕ} {X : Ω → Vec m} {ε : Ω → Vec n}
    {f g : Vec m → Vec n} (hX : Measurable X) (hε : Measurable ε)
    (hf : Measurable f) (hg : Measurable g) :
    modelRisk (modelLaw μ X ε f) g =
      ∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω) + ε ω)) ∂μ := by
  exact lintegral_map
    (measurable_sqDist (hg.comp measurable_fst) measurable_snd).ennreal_ofReal
    (hX.prodMk ((hf.comp hX).add hε))

private theorem risk_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ}
    {X : Ω → Vec m} {ε : Ω → Vec n} {f g : Vec m → Vec n}
    (hX : Measurable X) (hε : Measurable ε) (hindep : IndepFun X ε μ)
    (hsecond : ∀ i, MemLp (fun ω => ε ω i) 2 μ)
    (hcenter : ∀ i, (∫ ω, ε ω i ∂μ) = 0)
    (hf : Measurable f) (hg : Measurable g) :
    modelRisk (modelLaw μ X ε f) g =
      (∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ) +
      (∫⁻ ω, ENNReal.ofReal (sqDist (g (X ω)) (f (X ω))) ∂μ) := by
  let loss (z : Vec m × Vec n) := ENNReal.ofReal (sqDist (g z.1) (f z.1 + z.2))
  have hloss : Measurable loss :=
    (measurable_sqDist (hg.comp measurable_fst)
      ((hf.comp measurable_fst).add measurable_snd)).ennreal_ofReal
  let : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  let : IsProbabilityMeasure (μ.map ε) := Measure.isProbabilityMeasure_map hε.aemeasurable
  let noiseRisk := ∫⁻ ω, ENNReal.ofReal (sqDist (ε ω) 0) ∂μ
  let fitLoss (x : Vec m) := ENNReal.ofReal (sqDist (g x) (f x))
  have hfit : Measurable fitLoss := (measurable_sqDist hg hf).ennreal_ofReal
  have hinner (x : Vec m) :
      (∫⁻ e, loss (x, e) ∂μ.map ε) = noiseRisk + fitLoss x := by
    rw [lintegral_map (show Measurable (fun e => loss (x, e)) from
      hloss.comp (measurable_const.prodMk measurable_id)) hε]
    exact lintegral_shifted_sqDist hsecond hcenter (g x) (f x)
  calc
    modelRisk (modelLaw μ X ε f) g = ∫⁻ ω, loss (X ω, ε ω) ∂μ :=
      risk_eq_source hX hε hf hg
    _ = ∫⁻ z, loss z ∂(μ.map X).prod (μ.map ε) := by
      rw [← hindep.map_prod_eq_prod_map_map hX.aemeasurable hε.aemeasurable,
        lintegral_map hloss (hX.prodMk hε)]
    _ = ∫⁻ x, ∫⁻ e, loss (x, e) ∂μ.map ε ∂μ.map X := lintegral_prod loss hloss.aemeasurable
    _ = ∫⁻ x, noiseRisk + fitLoss x ∂μ.map X := lintegral_congr hinner
    _ = noiseRisk + ∫⁻ ω, fitLoss (X ω) ∂μ := by
      rw [lintegral_add_right _ hfit, lintegral_map hfit hX]
      simp

end OMA.P_mo_342988

open MeasureTheory ProbabilityTheory OMA.S_mo_342988 OMA.P_mo_342988

theorem OMA.solution : type_of% @OMA.S_mo_342988.main := by
  intro Ω mΩ m n μ hμ X ε hX hε hindep hsecond hcenter f hf
  refine ⟨Measure.isProbabilityMeasure_map (hX.prodMk ((hf.comp hX).add hε)).aemeasurable, ?_⟩
  intro g hg
  have hdecomp := risk_decomposition hX hε hindep hsecond hcenter hf hg
  refine ⟨risk_eq_source hX hε hf hg, hdecomp, ?_⟩
  rw [hdecomp, risk_decomposition hX hε hindep hsecond hcenter hf hf]
  simp only [sqDist, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero, ENNReal.ofReal_zero, lintegral_zero, add_zero]
  exact le_self_add

import OMAStatements.S_mo_178368

open OMA.S_mo_178368

open scoped ContDiff TensorProduct
open intervalIntegral MeasureTheory

noncomputable def I (f : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := ∫ s in (0:ℝ)..1, s ^ k * f (s * x)

lemma I_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (k : ℕ) (x0 : ℝ) :
    HasDerivAt (I f k) (I (deriv f) (k + 1) x0) x0 := by
  have hf' : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have cF : ∀ x : ℝ, Continuous fun s : ℝ => s ^ k * f (s * x) := fun x =>
    (continuous_pow k).mul (hf.continuous.comp (continuous_id.mul continuous_const))
  have cF' : Continuous fun p : ℝ × ℝ => p.2 ^ (k + 1) * deriv f (p.2 * p.1) :=
    (continuous_snd.pow _).mul (hf'.continuous.comp (continuous_snd.mul continuous_fst))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x0 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    cF'.continuousOn
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := (0:ℝ)) (b := 1)
    (F := fun x s => s ^ k * f (s * x)) (F' := fun x s => s ^ (k + 1) * deriv f (s * x))
    (x₀ := x0) (s := Metric.ball x0 1) (bound := fun _ => C)
    (Metric.ball_mem_nhds x0 one_pos)
    (Filter.Eventually.of_forall fun x => (cF x).aestronglyMeasurable)
    ((cF x0).intervalIntegrable _ _)
    (cF'.comp (Continuous.prodMk_right x0)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s hs x hx => by
      rw [Set.uIoc_of_le zero_le_one] at hs
      exact hC (x, s) ⟨Metric.ball_subset_closedBall hx, Set.Ioc_subset_Icc_self hs⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s _ x _ => by
      have h1 : HasDerivAt f (deriv f (s * x)) (s * x) :=
        (hf.differentiable (by simp) (s * x)).hasDerivAt
      have h2 := (h1.comp x ((hasDerivAt_id x).const_mul s)).const_mul (s ^ k)
      refine h2.congr_deriv ?_
      ring)
  exact this.2

lemma I_smooth (n : ℕ) : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ k, ContDiff ℝ n (I f k) := by
  induction n with
  | zero =>
    intro f hf k
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x => (I_deriv f hf k x).continuousAt
  | succ n ih =>
    intro f hf k
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (I_deriv f hf k x).differentiableAt, by simp, ?_⟩
    have e : deriv (I f k) = I (deriv f) (k + 1) := funext fun x => (I_deriv f hf k x).deriv
    rw [e]
    exact ih _ (contDiff_infty_iff_deriv.1 hf).2 _

lemma hadamard (f : Sm) (h : f.1 0 = 0) : t ∣ f := by
  have hf : ContDiff ℝ ∞ f.1 := f.2
  have hf' : ContDiff ℝ ∞ (deriv f.1) := (contDiff_infty_iff_deriv.1 hf).2
  have hg : ContDiff ℝ ∞ (I (deriv f.1) 0) :=
    contDiff_infty.2 fun n => I_smooth n _ hf' 0
  refine ⟨⟨_, hg⟩, Subtype.ext (funext fun x => ?_)⟩
  show f.1 x = x * I (deriv f.1) 0 x
  have d : ∀ s ∈ Set.uIcc (0:ℝ) 1,
      HasDerivAt (fun s => f.1 (s * x)) (x * deriv f.1 (s * x)) s := by
    intro s _
    have h1 : HasDerivAt f.1 (deriv f.1 (s * x)) (s * x) :=
      (hf.differentiable (by simp) (s * x)).hasDerivAt
    refine (h1.comp s ((hasDerivAt_id s).mul_const x)).congr_deriv ?_
    ring
  have c : Continuous fun s => x * deriv f.1 (s * x) :=
    continuous_const.mul (hf'.continuous.comp (continuous_id.mul continuous_const))
  have := integral_eq_sub_of_hasDerivAt d (c.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at this
  simp only [one_mul, zero_mul, h, sub_zero] at this
  simp only [I, pow_zero, one_mul]
  exact this.symm

theorem OMA.solution : type_of% @OMA.S_mo_178368.main := by
  have inj : Function.Injective (LinearMap.mulLeft Sm t) := by
    intro f g h
    have h' : ∀ x, x * f.1 x = x * g.1 x := fun x => congrFun (congrArg Subtype.val h) x
    have e : f.1 = g.1 := by
      refine Continuous.ext_on (dense_compl_singleton (0:ℝ))
        (ContDiff.continuous (n := ∞) f.2) (ContDiff.continuous (n := ∞) g.2) ?_
      intro x hx
      exact mul_left_cancel₀ hx (h' x)
    exact Subtype.ext e
  have dvd : ∀ f : Sm, t ∣ f ↔ f.1 0 = 0 := by
    intro f
    refine ⟨?_, hadamard f⟩
    rintro ⟨g, rfl⟩
    show (0:ℝ) * g.1 0 = 0
    exact zero_mul _
  have nt : Nontrivial (Sm ⧸ Ideal.span {t}) := by
    rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton, dvd]
    exact one_ne_zero
  have nt' : Nontrivial ((Sm ⧸ Ideal.span {t}) ⊗[Sm] Sm) :=
    (TensorProduct.rid Sm (Sm ⧸ Ideal.span {t})).toEquiv.nontrivial
  have zero : (LinearMap.mulLeft Sm t).lTensor (Sm ⧸ Ideal.span {t}) = 0 := by
    apply TensorProduct.ext'
    intro q f
    have h0 : t • q = 0 := by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      show Ideal.Quotient.mk (Ideal.span {t}) (t * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact dvd_mul_right t a
    rw [LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, LinearMap.zero_apply, ← smul_eq_mul,
      ← TensorProduct.smul_tmul, h0, TensorProduct.zero_tmul]
  refine ⟨inj, dvd, nt', zero, fun h => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne ((Sm ⧸ Ideal.span {t}) ⊗[Sm] Sm)
  exact hab (h (by rw [zero]; rfl))

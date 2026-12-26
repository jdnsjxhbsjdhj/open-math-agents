import OMAStatements.S_mo_273290
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_273290 Set Filter MeasureTheory
open scoped ContDiff Topology

namespace Volume273290

-- Separate the scalar differentiation from the geometry. Here g is the
-- radial restriction of the warping perturbation and A, B, C are the
-- two squared column norms and the Gram determinant of the columns.
private noncomputable def det (g : ℝ → ℝ) (A B C t : ℝ) : ℝ :=
  (1 + g t) ^ 2 * (1 + t ^ 2 * B) + t ^ 2 * A + t ^ 4 * C

private noncomputable def rate (g : ℝ → ℝ) (A B C t : ℝ) : ℝ :=
  2 * (1 + g t) * deriv g t * (1 + t ^ 2 * B) +
  (1 + g t) ^ 2 * (2 * t * B) + 2 * t * A + 4 * t ^ 3 * C

private lemma det_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g) (A B C t : ℝ) :
    HasDerivAt (det g A B C) (rate g A B C t) t := by
  have ht := hasDerivAt_id' t
  have hu := ((hg t).hasDerivAt.const_add 1).fun_pow 2
  have hv := (((ht.fun_pow 2).mul_const B).const_add 1)
  have h := ((hu.fun_mul hv).fun_add ((ht.fun_pow 2).mul_const A)).fun_add
    ((ht.fun_pow 4).mul_const C)
  convert! h using 1
  simp [rate]

private lemma det_first {g : ℝ → ℝ} (hg : Differentiable ℝ g) (hg0 : 0 < 1 + g 0)
    (A B C : ℝ) :
    HasDerivAt (fun t => Real.sqrt (det g A B C t)) (deriv g 0) 0 := by
  have he : det g A B C 0 = (1 + g 0) ^ 2 := by simp [det]
  have hn : det g A B C 0 ≠ 0 := by rw [he]; positivity
  convert (det_deriv hg A B C 0).sqrt hn using 1
  rw [he, Real.sqrt_sq hg0.le, eq_div_iff (by positivity)]
  simp [rate]
  ring

private lemma rate_deriv {g : ℝ → ℝ} (hg : Differentiable ℝ g) (h0 : g 0 = 0)
    (h1 : deriv g 0 = 0) (h2 : HasDerivAt (deriv g) 0 0) (A B C : ℝ) :
    HasDerivAt (rate g A B C) (2 * (A + B)) 0 := by
  have ht := hasDerivAt_id' (0 : ℝ)
  have hu := (hg 0).hasDerivAt.const_add 1
  have hv := ((ht.fun_pow 2).mul_const B).const_add 1
  have h₁ := ((hu.const_mul 2).fun_mul h2).fun_mul hv
  have h₂ := (hu.fun_pow 2).fun_mul ((ht.const_mul 2).mul_const B)
  have h₃ := ((ht.const_mul 2).mul_const A)
  have h₄ := ((ht.fun_pow 3).const_mul 4).mul_const C
  convert! ((h₁.fun_add h₂).fun_add h₃).fun_add h₄ using 1
  simp [h0, h1]
  ring

private lemma det_second {g : ℝ → ℝ} (hg : Differentiable ℝ g) (h0 : g 0 = 0)
    (h1 : deriv g 0 = 0) (h2 : HasDerivAt (deriv g) 0 0) (A B C : ℝ) :
    deriv (deriv (fun t => Real.sqrt (det g A B C t))) 0 = A + B := by
  have hp : 0 < 1 + g 0 := by simp [h0]
  have he : det g A B C 0 = 1 := by simp [det, h0]
  have hr := rate_deriv hg h0 h1 h2 A B C
  have hd := (det_first hg hp A B C).const_mul 2
  have h := hr.fun_div hd (by simp [he])
  have hf : HasDerivAt (deriv (fun t => Real.sqrt (det g A B C t))) (A + B) 0 := by
    have heq : deriv (fun t => Real.sqrt (det g A B C t)) =ᶠ[𝓝 0]
        fun t => rate g A B C t / (2 * Real.sqrt (det g A B C t)) := by
      filter_upwards [(det_deriv hg A B C 0).continuousAt.eventually_ne
        (show det g A B C 0 ≠ 0 by simp [he])] with t ht
      exact ((det_deriv hg A B C t).sqrt ht).deriv
    apply HasDerivAt.congr_of_eventuallyEq _ heq
    convert! h using 1
    simp [he, h1]
    ring
  exact hf.deriv

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma radial {G : E → ℝ} (h : FlatJet G) (z u : E) :
    Differentiable ℝ (fun t : ℝ => G (z + t • u)) ∧
    deriv (fun t : ℝ => G (z + t • u)) 0 = fderiv ℝ G z u := by
  have hg := h.1.differentiable (by simp)
  refine ⟨hg.comp (show Differentiable ℝ (fun t : ℝ => z + t • u) by fun_prop), ?_⟩
  have hline := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add z
  simpa [Function.comp_def] using
    (((hg _).hasFDerivAt.comp_hasDerivAt 0 hline).deriv)

private lemma first_density {G : E → ℝ} (h : FlatJet G) {z : E}
    (hz : 0 < 1 + G z) (u a b : E) :
    deriv (density G z u a b) 0 = fderiv ℝ G z u := by
  obtain ⟨hd, he⟩ := radial h z u
  rw [← he]
  exact (det_first hd (by simpa using hz) (‖a‖ ^ 2) (‖b‖ ^ 2)
    (‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2)).deriv

private lemma second_density {G : E → ℝ} (h : FlatJet G) (u a b : E) :
    deriv (deriv (density G 0 u a b)) 0 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨hd, he⟩ := radial h 0 u
  rw [h.2.2.1, zero_apply] at he
  exact det_second hd (by simp [h.2.1]) he (by simpa using h.2.2.2 u)
    (‖a‖ ^ 2) (‖b‖ ^ 2) (‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2)

private lemma slice {G : E → ℝ} {z : E} (hz : 0 < 1 + G z) : reduced G z = G z := by
  have hQ : volume.real Q = 1 := by
    rw [Measure.real_def, Q, Measure.volume_eq_prod, Measure.prod_prod]
    simp [Real.volume_Icc]
  unfold reduced
  rw [setIntegral_const, hQ, one_smul]
  simp [density, Real.sqrt_sq hz.le]

private lemma compactQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc

-- The Hessian is the normal Dirichlet form. Its null vectors have
-- both column derivatives zero, so they are constant across Q.
private lemma kernel {v : ℝ × ℝ → E} (hv : ContDiff ℝ ∞ v)
    (he : (∫ p in Q, ‖dx v p‖ ^ 2 + ‖dy v p‖ ^ 2) = 0) :
    ∀ p ∈ Q, ∀ q ∈ Q, v p = v q := by
  let W := fun p => ‖dx v p‖ ^ 2 + ‖dy v p‖ ^ 2
  have hd := hv.continuous_fderiv (by simp)
  have hx : Continuous (dx v) := hd.clm_apply continuous_const
  have hy : Continuous (dy v) := hd.clm_apply continuous_const
  have hw : Continuous W := (hx.norm.pow 2).add (hy.norm.pow 2)
  have ha : W =ᵐ[volume.restrict Q] 0 :=
    (integral_eq_zero_iff_of_nonneg (f := W)
      (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (hw.continuousOn.integrableOn_compact compactQ)).mp he
  have hz : EqOn W 0 Q := Measure.eqOn_of_ae_eq ha hw.continuousOn continuousOn_const (by
    rw [Q, interior_prod_eq, closure_prod_eq, closure_interior_Icc zero_ne_one])
  have hD (p : ℝ × ℝ) (hp : p ∈ Q) : fderiv ℝ v p = 0 := by
    have hs : ‖dx v p‖ ^ 2 + ‖dy v p‖ ^ 2 = 0 := hz hp
    have hx0 : dx v p = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖dy v p‖])
    have hy0 : dy v p = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖dx v p‖])
    apply ContinuousLinearMap.ext
    intro z
    have hdec : z = z.1 • ((1, 0) : ℝ × ℝ) + z.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    unfold dx at hx0
    unfold dy at hy0
    rw [hdec, map_add, map_smul, map_smul, hx0, hy0]
    simp
  have hcv : Convex ℝ Q := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hQ : (interior Q).Nonempty := by
    rw [Q, interior_prod_eq, interior_Icc]
    exact (nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)
  have hdiff := hv.differentiable (by simp)
  intro p hp q hq
  exact hcv.is_const_of_fderivWithin_eq_zero hdiff.differentiableOn
    (fun z hz' => ((hdiff z).fderivWithin (uniqueDiffOn_convex hcv hQ z hz')).trans
      (hD z hz')) hp hq

private theorem realize [FiniteDimensional ℝ E] {G : E → ℝ} (h : FlatJet G) :
    Realized G := by
  have h0 : 0 < 1 + G 0 := by simp [h.2.1]
  refine ⟨h, isOpen_lt continuous_const (continuous_const.add h.1.continuous),
    h0, fun _ hz => slice hz, ?_, ?_⟩
  · intro v hv
    have hfirst (z : E) (hz : 0 < 1 + G z) :
        first G z v = fderiv ℝ G z (∫ p in Q, v p) := by
      simp only [first, first_density h hz]
      exact (fderiv ℝ G z).integral_comp_comm
        (hv.continuous.continuousOn.integrableOn_compact compactQ)
    have hsecond : second G v = (∫ p in Q, ‖dx v p‖ ^ 2 + ‖dy v p‖ ^ 2) := by
      simp only [second, second_density h]
    refine ⟨?_, ?_, hsecond, ?_, ?_⟩
    · rw [hfirst 0 h0, h.2.2.1, zero_apply]
    · intro z hz hm
      rw [hfirst z hz, hm, map_zero]
    · rw [hsecond]
      exact integral_nonneg (fun p => add_nonneg (sq_nonneg _) (sq_nonneg _))
    · rw [hsecond]
      exact kernel hv
  · intro z
    simp [second, second_density h, dx, dy]

-- Cubing a nonnegative defining function forces the first two derivatives
-- to vanish at every zero, without changing the zero set.
private lemma cube {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) :
    FlatJet (fun z => f z ^ 3) := by
  have hd := hf.differentiable (by simp)
  refine ⟨hf.pow 3, by simp [h0], ?_, ?_⟩
  · simpa [h0] using ((hd 0).hasFDerivAt.pow 3).fderiv
  intro u
  let g : ℝ → ℝ := fun t => f (t • u)
  have hg : ContDiff ℝ ∞ g := hf.comp (show ContDiff ℝ ∞ (fun t : ℝ => t • u) by fun_prop)
  obtain ⟨hg', hg''⟩ := contDiff_infty_iff_deriv.mp hg
  have he : deriv (fun t => g t ^ 3) = fun t => 3 * g t ^ 2 * deriv g t := by
    funext t
    simpa using ((hg' t).hasDerivAt.fun_pow 3).deriv
  change HasDerivAt (deriv (fun t => g t ^ 3)) 0 0
  rw [he]
  have hz : g 0 = 0 := by simp [g, h0]
  simpa [hz] using ((((hg' 0).hasDerivAt.fun_pow 2).const_mul 3).fun_mul
    ((hg''.differentiable (by simp) 0).hasDerivAt))

end Volume273290

open Volume273290

theorem OMA.solution : type_of% @OMA.S_mo_273290.main := by
  intro F _ _ _
  refine ⟨fun G h => realize h, ?_⟩
  intro Z hZ hz
  obtain ⟨f, hf, hs, hr⟩ := hZ.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have he (z : F) : f z = 0 ↔ z ∈ Z := by
    have hh : f z ≠ 0 ↔ z ∉ Z := by rw [← Function.mem_support, hf]; rfl
    exact not_iff_not.mp hh
  have hp (z : F) : 0 < 1 + f z ^ 3 :=
    add_pos_of_pos_of_nonneg one_pos (pow_nonneg (hr ⟨z, rfl⟩).1 _)
  refine ⟨fun z => f z ^ 3, realize (cube hs ((he 0).mpr hz)), hp, ?_⟩
  ext z
  rw [Set.mem_ofPred_eq, slice (G := fun x => f x ^ 3) (hp z)]
  simp [he z]

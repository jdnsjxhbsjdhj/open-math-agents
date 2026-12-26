import OMAStatements.S_mo_308305
import Mathlib

section

open OMA.S_mo_308305 MeasureTheory Set

theorem mo308305_ii {w : ℝ → ℝ} (h : IntegrableOn w (Icc 0 1)) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable w volume 0 x :=
  (h.mono_set (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ hx)).intervalIntegrable

theorem mo308305_memLp {f : ℝ → ℝ} {p} (h : ContinuousOn f (Icc 0 1)) :
    MemLp f p (volume.restrict (Icc 0 1)) :=
  let ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  .of_bound (h.aestronglyMeasurable measurableSet_Icc) C
    (ae_restrict_of_forall_mem measurableSet_Icc hC)

theorem mo308305_ac {f g : ℝ → ℝ} {a b : ℝ} (K : ℝ) (hf : AbsolutelyContinuousOnInterval f a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (g x) (g y) ≤ dist (f x) (f y) / K) :
    AbsolutelyContinuousOnInterval g a b :=
  squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg)
    (Filter.eventually_inf_principal.2 (.of_forall fun _ hE =>
      (Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2).trans_eq
        (Finset.sum_div ..).symm))
    (zero_div K ▸ hf.div_const K)

theorem mo308305_key {f f' : ℝ → ℝ} (h : IntegrableOn f' (Icc 0 1))
    (hf : ∀ x ∈ Icc 0 1, f x = f 0 + ∫ t in 0..x, f' t) :
    AbsolutelyContinuousOnInterval f 0 1 ∧ ∀ᵐ t, t ∈ Ioo 0 1 → HasDerivAt f (f' t) t := by
  have hI := mo308305_ii h ⟨zero_le_one, le_rfl⟩
  refine ⟨mo308305_ac 1 (hI.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    fun x hx y hy => ?_, ?_⟩
  · rw [uIcc_of_le zero_le_one] at hx hy
    rw [div_one, hf x hx, hf y hy, dist_add_left]
  filter_upwards [hI.ae_hasDerivAt_integral] with t ht h't
  exact ((ht (Icc_subset_uIcc (Ioo_subset_Icc_self h't)) 0 left_mem_uIcc).const_add
    (f 0)).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds h't.1 h't.2) hf)

theorem mo308305_cont {f f' : ℝ → ℝ} (h : IntegrableOn f' (Icc 0 1))
    (hf : ∀ x ∈ Icc 0 1, f x = f 0 + ∫ t in 0..x, f' t) : ContinuousOn f (Icc 0 1) :=
  (mo308305_key h hf).1.continuousOn.mono Icc_subset_uIcc

theorem mo308305_int : ∀ k (f : ℝ → ℝ), IsSobolev k f → IntegrableOn f (Icc 0 1)
  | 0, _, h => MemLp.integrable one_le_two h
  | k + 1, _, ⟨f', h, e⟩ => (mo308305_cont (mo308305_int k f' h) e).integrableOn_Icc

theorem mo308305_mono : ∀ k (f : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev k f
  | 0, _, ⟨f', h, e⟩ => mo308305_memLp (mo308305_cont (mo308305_int 0 f' h) e)
  | k + 1, _, ⟨f', h, e⟩ => ⟨f', mo308305_mono k f' h, e⟩

theorem mo308305_ftc {u w : ℝ → ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 1 ∧ ∀ᵐ t, t ∈ Ioo 0 1 → HasDerivAt u (w t) t)
    (x) (hx : x ∈ Icc (0:ℝ) 1) : u x = u 0 + ∫ t in 0..x, w t := by
  rw [intervalIntegral.integral_congr_ae (g := deriv u),
    (hu.1.mono (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx))).integral_deriv_eq_sub]
  · ring
  filter_upwards [hu.2, compl_mem_ae_iff.2 (measure_singleton 1)] with t ht ht1 htx
  rw [uIoc_of_le hx.1] at htx
  exact (ht ⟨htx.1, (htx.2.trans hx.2).lt_of_ne ht1⟩).deriv.symm

theorem mo308305_inv {u u' : ℝ → ℝ} (hu' : IntegrableOn u' (Icc 0 1))
    (hu : ∀ x ∈ Icc 0 1, u x = u 0 + ∫ t in 0..x, u' t) (hpos : ∀ x ∈ Icc (0:ℝ) 1, 0 < u x) :
    ∀ x ∈ Icc (0:ℝ) 1, (u x)⁻¹ = (u 0)⁻¹ + ∫ t in 0..x, -u' t * ((u t)⁻¹ * (u t)⁻¹) := by
  obtain ⟨c, hc, hcu⟩ := isCompact_Icc.exists_forall_le' (mo308305_cont hu' hu).norm
    fun x hx => norm_pos_iff.2 (hpos x hx).ne'
  refine mo308305_ftc ⟨mo308305_ac (c * c) (mo308305_key hu' hu).1 fun x hx y hy => ?_, ?_⟩
  · rw [uIcc_of_le zero_le_one] at hx hy
    rw [dist_inv_inv₀ (hpos x hx).ne' (hpos y hy).ne']
    gcongr <;> exact hcu _ ‹_›
  filter_upwards [(mo308305_key hu' hu).2] with t h ht
  exact ((h ht).fun_inv (hpos t (Ioo_subset_Icc_self ht)).ne').congr_deriv (by ring)

theorem mo308305_add : ∀ k (f g : ℝ → ℝ), IsSobolev k f → IsSobolev k g →
    IsSobolev k (fun x => f x + g x)
  | 0, _, _, hf, hg => MemLp.add hf hg
  | k + 1, _, _, ⟨f', hf', e⟩, ⟨g', hg', e'⟩ => ⟨_, mo308305_add k f' g' hf' hg', fun x hx => by
    simp only [e x hx, e' x hx, intervalIntegral.integral_add
      (mo308305_ii (mo308305_int k f' hf') hx) (mo308305_ii (mo308305_int k g' hg') hx)]
    ring⟩

theorem mo308305_neg : ∀ k (f : ℝ → ℝ), IsSobolev k f → IsSobolev k (fun x => -f x)
  | 0, _, h => MemLp.neg h
  | k + 1, _, ⟨f', h, e⟩ => ⟨_, mo308305_neg k f' h, fun x hx => by
    simp only [e x hx, intervalIntegral.integral_neg]
    ring⟩

theorem mo308305_step (k : ℕ)
    (hM : ∀ a b : ℝ → ℝ, IsSobolev k a → IsSobolev (k + 1) b → IsSobolev k (fun x => a x * b x))
    (f g : ℝ → ℝ) (hf : IsSobolev (k + 1) f) (hg : IsSobolev (k + 1) g) :
    IsSobolev (k + 1) (fun x => f x * g x) :=
  let ⟨f', hf', e⟩ := hf
  let ⟨g', hg', e'⟩ := hg
  let A := mo308305_key (mo308305_int k f' hf') e
  let B := mo308305_key (mo308305_int k g' hg') e'
  ⟨_, mo308305_add k _ _ (hM f' g hf' hg) (hM g' f hg' hf), mo308305_ftc ⟨A.1.fun_mul B.1, by
    filter_upwards [A.2, B.2] with t h1 h2 ht
    exact ((h1 ht).fun_mul (h2 ht)).congr_deriv (by ring)⟩⟩

theorem mo308305_prod : ∀ k (f g : ℝ → ℝ), IsSobolev (k + 1) f → IsSobolev (k + 1) g →
    IsSobolev (k + 1) (fun x => f x * g x)
  | 0 => mo308305_step 0 fun _ _ ha ⟨b', hb', e⟩ =>
    (mo308305_memLp (p := ⊤) (mo308305_cont (mo308305_int 0 b' hb') e)).mul' ha
  | k + 1 => mo308305_step (k + 1) fun a b ha hb =>
    mo308305_prod k a b ha (mo308305_mono (k + 1) b hb)

theorem OMA.solution : type_of% @OMA.S_mo_308305.main := by
  intro k
  induction k with
  | zero =>
    intro g ⟨g', hg', e⟩ hpos
    have hc := (mo308305_cont (mo308305_int 0 g' hg') e).inv₀ fun x hx => (hpos x hx).ne'
    exact ⟨_, (mo308305_memLp (p := ⊤) (hc.mul hc)).mul' (mo308305_neg 0 g' hg'),
      mo308305_inv (mo308305_int 0 g' hg') e hpos⟩
  | succ j ih =>
    intro g hg hpos
    have hi := ih g (mo308305_mono _ g hg) hpos
    obtain ⟨g', hg', e⟩ := hg
    exact ⟨_, mo308305_prod j _ _ (mo308305_neg _ g' hg') (mo308305_prod j _ _ hi hi),
      mo308305_inv (mo308305_int _ g' hg') e hpos⟩

end

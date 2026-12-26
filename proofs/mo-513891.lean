import OMAStatements.S_mo_513891
open Complex Set OMA.S_mo_513891
namespace OMA_Helpers
noncomputable def cut (u : ℝ) := max 0 (min u 1)
lemma cut_mem (u : ℝ) : cut u ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
lemma cut_eq {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : cut u = u :=
  by rw [cut, min_eq_left hu.2, max_eq_right hu.1]
abbrev P := ℝ × ℝ

lemma fixed {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : X → ℂ) (hf : Continuous f)
    (z : ℂ) (he : ∀ x, exp (f x) = z) (x y : X) : f x = f y := by
  obtain ⟨g, -, hu⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    (ContinuousMap.const X z) (a₀ := y) (e₀ := f y) (he y)
    (fun _ => show z ≠ 0 from (he y) ▸ exp_ne_zero (f y))
  exact DFunLike.congr_fun ((hu ⟨f,hf⟩ ⟨rfl, funext he⟩).trans
    (hu (ContinuousMap.const X (f y)) ⟨rfl, funext fun _ => he y⟩).symm) x

variable {γ : ℝ → ℂ}

noncomputable def avg (γ : ℝ → ℂ) (t u : ℝ) :=
  ∫ x in (0 : ℝ)..1, deriv γ (t + x * u)

lemma avg_cont (h : ContDiff ℝ 1 γ) :
    Continuous (fun p : ℝ × ℝ => avg γ p.1 p.2) := by
  have hd := h.continuous_deriv le_rfl
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : ℝ × ℝ => fun x => deriv γ (p.1 + x * p.2))
    (by unfold Function.uncurry; fun_prop) 0 1

lemma avg_mul (h : ContDiff ℝ 1 γ) (t u : ℝ) :
    u • avg γ t u = γ (t + u) - γ t := by
  have hd := h.continuous_deriv le_rfl
  unfold avg
  rw [← intervalIntegral.integral_smul]
  have e : ∀ x : ℝ, HasDerivAt (fun y => γ (t + y * u))
      (u • deriv γ (t + x * u)) x := by
    intro x
    have d : HasDerivAt (fun y => t + y * u) u x := by
      simpa using (((hasDerivAt_id' x).mul_const u).const_add t)
    exact ((h.differentiable one_ne_zero _).hasDerivAt.scomp x d)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => e x)
    ((show Continuous (fun x : ℝ => u • deriv γ (t + x * u)) by fun_prop).intervalIntegrable _ _)]
  simp

lemma reduce (hp : Function.Periodic γ 1) (t : ℝ) :
    γ (Int.fract t) = γ t := by
  simpa only [Int.fract, zsmul_eq_mul, mul_one] using hp.sub_zsmul_eq (x := t) ⌊t⌋

lemma sep (hp : Function.Periodic γ 1) (hi : InjOn γ (Ico 0 1))
    (t u : ℝ) (hu : 0 < u) (hv : u < 1) : γ (t + u) ≠ γ t := by
  intro e
  have a := hi (show Int.fract (t+u) ∈ Ico (0:ℝ) 1 from
    ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (by rw [reduce hp, reduce hp, e])
  unfold Int.fract at a
  have b : ⌊t⌋ < ⌊t+u⌋ := by exact_mod_cast (show (⌊t⌋ : ℝ) < ⌊t+u⌋ by linarith)
  have c : ⌊t+u⌋ < ⌊t⌋ + 1 := by exact_mod_cast (show (⌊t+u⌋ : ℝ) < ⌊t⌋ + 1 by linarith)
  omega

noncomputable def chord (γ : ℝ → ℂ) (t u : ℝ) :=
  avg γ t u - avg γ (t+u) (1-u)

lemma flip (hp : Function.Periodic γ 1) (t u : ℝ) :
    chord γ (t+u) (1-u) = -chord γ t u := by
  have d : ∀ x, deriv γ (x+1) = deriv γ x := by
    intro x
    rw [← deriv_comp_add_const, show (fun y => γ (y+1)) = γ from funext hp]
  unfold chord
  rw [show t+u+(1-u) = t+1 by ring, sub_sub_cancel, neg_sub]
  unfold avg
  simp_rw [show ∀ x : ℝ, t+1+x*u = t+x*u+1 by intro; ring, d]

lemma start (h : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1) (t : ℝ) :
    chord γ t 0 = deriv γ t := by
  have a := avg_mul h t 1
  rw [one_smul, hp, sub_self] at a
  simp [chord, a, show avg γ t 0 = deriv γ t by simp [avg]]

lemma finish (h : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1) (t : ℝ) :
    chord γ t 1 = -deriv γ t := by
  simpa [start h hp] using flip hp t 0

lemma interior (h : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
    (t u : ℝ) (hu : 0 < u) (hv : u < 1) :
    chord γ t u = (u⁻¹ + (1-u)⁻¹) • (γ (t+u) - γ t) := by
  have a := avg_mul h (t+u) (1-u)
  rw [show t+u+(1-u) = t+1 by ring, hp, ← neg_sub (γ (t+u))] at a
  rw [chord, add_smul, ← avg_mul h t u, inv_smul_smul₀ hu.ne',
    avg_mul h, ← neg_neg (γ (t+u) - γ t), ← a, smul_neg,
    inv_smul_smul₀ (sub_pos.mpr hv).ne', sub_eq_add_neg]


lemma liftChord (h : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) (hv : ∀ t, deriv γ t ≠ 0) :
    ∃ L : P → ℂ, Continuous L ∧ ∀ t u, exp (L (t,u)) = chord γ t (cut u) := by
  let f : P → ℂ := fun p => chord γ p.1 (cut p.2)
  have hc : Continuous cut := by unfold cut; fun_prop
  have hf : Continuous f := by
    exact ((avg_cont h).comp (show Continuous (fun p : P => (p.1, cut p.2)) by fun_prop)).sub
      ((avg_cont h).comp (show Continuous (fun p : P => (p.1 + cut p.2, 1-cut p.2)) by fun_prop))
  have hn : ∀ p : P, f p ≠ 0 := by
    rintro ⟨t,u⟩
    change chord γ t (cut u) ≠ 0
    obtain ⟨a,b⟩ := cut_mem u
    rcases a.eq_or_lt with e|a
    · rw [← e, start h hp]; exact hv t
    rcases b.eq_or_lt with e|b
    · rw [e, finish h hp]; exact neg_ne_zero.mpr (hv t)
    rw [interior h hp t _ a b]
    exact smul_ne_zero (ne_of_gt (add_pos (inv_pos.mpr a) (inv_pos.mpr (sub_pos.mpr b))))
      (sub_ne_zero.mpr (sep hp hi _ _ a b))
  obtain ⟨L, ⟨-,e⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f,hf⟩ (a₀ := (0,0)) (exp_log (hn (0,0))) hn
  exact ⟨L,L.continuous,fun t u => congrFun e (t,u)⟩

lemma shift (hp : Function.Periodic γ 1) (L : P → ℂ) (hc : Continuous L)
    (he : ∀ t u, exp (L (t,u)) = chord γ t (cut u)) (s t : ℝ) :
    L (t+1,0) - L (t,0) = 2 * (L (s,1) - L (s,0)) := by
  have cc : Continuous cut := by unfold cut; fun_prop
  let f : P → ℂ := fun p => L (p.1 + cut p.2, 1-cut p.2) - L p
  have hf : Continuous f := by unfold f; fun_prop
  have fe : ∀ p, exp (f p) = -1 := by
    rintro ⟨x,u⟩
    change exp (L (x+cut u,1-cut u) - L (x,u)) = -1
    have m := cut_mem u
    rw [exp_sub, he, cut_eq (show 1-cut u ∈ Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr m.2, sub_le_self _ m.1⟩), flip hp, ← he, neg_div, div_self (exp_ne_zero _)]
  have a := fixed f hf _ fe (t,0) (s,0)
  have b := fixed f hf _ fe (t,1) (s,0)
  simp [f,cut] at a b
  linear_combination a + b

lemma vertical (z : ℂ) (hr : z.re = 0) (hn : z ≠ 0) :
    arg (-z) - arg z = Real.pi * (if z.im < 0 then (1:ℝ) else -1) := by
  have e : z = (z.im : ℂ) * I := by apply Complex.ext <;> simp [hr]
  have hi : z.im ≠ 0 := fun h => hn (by rw [e,h]; simp)
  split_ifs with h
  · have a : -z = ((-z.im : ℝ) : ℂ) * I := by rw [ofReal_neg, neg_mul, ← e]
    have b : z = ((-z.im : ℝ) : ℂ) * -I := by rw [mul_neg, ← a, neg_neg]
    rw [a, arg_real_mul _ (neg_pos.mpr h), b, arg_real_mul _ (neg_pos.mpr h), arg_I, arg_neg_I]
    ring
  · have p := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hi)
    rw [e, ← mul_neg, arg_real_mul _ p, arg_real_mul _ p, arg_I, arg_neg_I]
    ring

lemma angle (h : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
    (hv : ∀ t, deriv γ t ≠ 0) (L : P → ℂ) (hc : Continuous L)
    (he : ∀ t u, exp (L (t,u)) = chord γ t (cut u)) (s : ℝ)
    (hs : ∀ t, (γ s).re ≤ (γ t).re) :
    (L (s,1) - L (s,0)).im =
      Real.pi * (if (deriv γ s).im < 0 then (1:ℝ) else -1) := by
  have hm : IsLocalMin (reCLM ∘ γ) s := Filter.Eventually.of_forall hs
  have hr : (deriv γ s).re = 0 := hm.hasDerivAt_eq_zero
    (reCLM.hasFDerivAt.comp_hasDerivAt s ((h.differentiable one_ne_zero s).hasDerivAt))
  let g := fun u : ℝ => exp (L (s,u))
  have hg : Continuous g := by unfold g; fun_prop
  have gr : ∀ u, 0 ≤ (g u).re := by
    intro u
    unfold g
    rw [he]
    obtain ⟨a,b⟩ := cut_mem u
    rcases a.eq_or_lt with e|a
    · rw [← e, start h hp, hr]
    rcases b.eq_or_lt with e|b
    · rw [e, finish h hp, neg_re, hr, neg_zero]
    rw [interior h hp s _ a b, smul_re, smul_eq_mul, sub_re]
    exact mul_nonneg (add_pos (inv_pos.mpr a) (inv_pos.mpr (sub_pos.mpr b))).le
      (sub_nonneg.mpr (hs _))
  have gl : Continuous (fun u => log (g u)) := by
    apply Continuous.clog hg
    intro u
    rcases (gr u).eq_or_lt with e|e
    · exact Or.inr (fun hi => exp_ne_zero (L (s,u)) (Complex.ext e.symm hi))
    · exact Or.inl e
  have q := fixed (fun u => L (s,u) - log (g u))
    ((hc.comp (continuous_const.prodMk continuous_id)).sub gl) 1
    (fun u => by rw [exp_sub, exp_log (exp_ne_zero _), div_self (exp_ne_zero _)]) 1 0
  have a : g 1 = -deriv γ s := by simp [g,he,cut,finish h hp]
  have b : g 0 = deriv γ s := by simp [g,he,cut,start h hp]
  rw [a,b] at q
  rw [show L (s,1) - L (s,0) = log (-deriv γ s) - log (deriv γ s) by linear_combination q,
    sub_im, log_im, log_im]
  exact vertical _ hr (hv s)

lemma turning (h : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
    (hi : InjOn γ (Ico 0 1)) (hv : ∀ t, deriv γ t ≠ 0) :
    ∃ n : ℤ, HasDegree (deriv γ) n ∧ (n = 1 ∨ n = -1) ∧
      ∀ s : ℝ, (∀ t : ℝ, (γ s).re ≤ (γ t).re) →
        n = if (deriv γ s).im < 0 then 1 else -1 := by
  obtain ⟨L,hc,he⟩ := liftChord h hp hi hv
  obtain ⟨s, -, hs⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) (continuous_re.comp h.continuous).continuousOn
  have hm : ∀ t, (γ s).re ≤ (γ t).re := by
    intro t
    rw [← reduce hp t]
    exact hs ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
  let n := fun x => if (deriv γ x).im < 0 then (1:ℤ) else -1
  have deg : ∀ x, (∀ t, (γ x).re ≤ (γ t).re) → ∀ t : ℝ,
      (L (t+1,0)).im - (L (t,0)).im = 2 * Real.pi * (n x : ℝ) := by
    intro x hx t
    rw [← sub_im, shift hp L hc he x t, two_mul, add_im, angle h hp hv L hc he x hx]
    unfold n
    split <;> norm_num <;> ring
  refine ⟨n s, ⟨fun t => L (t,0), by fun_prop, fun t => ?_, deg s hm⟩, ?_, ?_⟩
  · simp [he,cut,start h hp]
  · unfold n; split <;> simp
  · intro x hx
    have e := (deg s hm 0).symm.trans (deg x hx 0)
    exact_mod_cast (mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) e :
      (n s : ℝ) = (n x : ℝ))

lemma coords (A : ℂ →L[ℝ] ℝ) (z : ℂ) :
    A z = z.re * A 1 + z.im * A I := by
  have e : z.re • (1:ℂ) + z.im • I = z := by simp [real_smul]
  exact (congrArg A e).symm.trans (by rw [map_add,map_smul,map_smul]; rfl)

lemma transfer (g : ℝ → ℂ) (hg : Continuous g) (hp : Function.Periodic γ 1)
    (hv : ∀ t, deriv γ t ≠ 0) (hd : Continuous (deriv γ))
    (gp : Function.Periodic g 1) (gn : ∀ t, g t ≠ 0)
    (go : ∀ t, (g t * I / deriv γ t).re = 0)
    {n : ℤ} (hn : HasDegree (deriv γ) n) : HasDegree g n := by
  obtain ⟨L,hc,he,ha⟩ := hn
  let q := fun t => g t * I / deriv γ t
  have qn : ∀ t, q t ≠ 0 := fun t => div_ne_zero (mul_ne_zero (gn t) I_ne_zero) (hv t)
  have cq : Continuous q := (hg.mul continuous_const).div hd hv
  have cl : Continuous (fun t => log (q t)) :=
    cq.clog fun t => Or.inr fun e => qn t (Complex.ext (go t) e)
  refine ⟨fun t => L t + log (q t) - log I, by fun_prop, ?_, ?_⟩
  · intro t
    rw [exp_sub, exp_add, he, exp_log (qn t), exp_log I_ne_zero]
    unfold q
    field_simp [hv t, I_ne_zero]
  · intro t
    have d : deriv γ (t+1) = deriv γ t := by
      rw [← deriv_comp_add_const, show (fun y => γ (y+1)) = γ from funext hp]
    have e : q (t+1) = q t := by unfold q; rw [gp,d]
    simp only [e, sub_im, add_im]
    linarith [ha t]

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_513891.main := by
  intro c r _ φ hφ hr γ h hp hi hv hl
  have level (t : ℝ) : γ t ∈ Metric.ball c r ∧ φ (γ t) = 0 := by
    change γ t ∈ {z ∈ Metric.ball c r | φ z = 0}
    rw [← hl]
    exact mem_range_self t
  obtain ⟨n,hn,hs⟩ := turning h hp hi hv
  refine ⟨n, ?_, hs⟩
  apply transfer _ _ hp hv (h.continuous_deriv le_rfl) _ _ _ hn
  · have hc : Continuous (fun t => fderiv ℝ φ (γ t)) :=
      (hφ.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).comp_continuous
        h.continuous (fun t => (level t).1)
    unfold tangentField
    fun_prop
  · intro t
    simp only [hp t]
  · intro t e
    apply hr _ (level t).1 (level t).2
    have a := congrArg Complex.re e
    have b := congrArg Complex.im e
    simp [tangentField] at a b
    apply ContinuousLinearMap.ext
    intro z
    rw [coords]
    simp [a,b]
  · intro t
    have d := ((hφ.differentiableOn one_ne_zero _ (level t).1).differentiableAt
      (Metric.isOpen_ball.mem_nhds (level t).1)).hasFDerivAt
    have a := (d.comp_hasDerivAt t (h.differentiable one_ne_zero t).hasDerivAt).deriv
    rw [show φ ∘ γ = fun _ => 0 from funext fun x => (level x).2,
      deriv_const, coords] at a
    simp [div_re, tangentField, ← add_div]
    left
    linear_combination -a

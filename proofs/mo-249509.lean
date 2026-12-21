import OMAStatements.S_mo_249509

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_249509.main := by
  intro p h1 h2
  refine ⟨fun x hx => (contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt,
    fun x hx => ⟨rpow_pos_of_pos hx p, ?_⟩⟩
  rw [show deriv (· ^ p) = (fun y : ℝ => p * y ^ (p - 1)) from
    funext (Real.deriv_rpow_const · p), deriv_const_mul_field']
  simp only [Real.deriv_rpow_const, rpow_sub hx, rpow_one]
  calc
    0 ≤ x ^ p * (1 - p ^ 2) := mul_nonneg (rpow_pos_of_pos hx p).le (by nlinarith)
    _ = _ := by field_simp; ring

namespace OMA.S_mo_249509.Rays

open Set Filter Metric
open scoped Topology
variable {f g u : ℝ → ℝ}

private theorem diff_at (hf : ContDiffOn ℝ 2 f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x := by
  have hf' : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi le_rfl
  exact ⟨(hf.differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx),
    (hf'.differentiableOn (by decide) x hx).differentiableAt (Ioi_mem_nhds hx)⟩

private theorem continuous_D (hf : ContDiffOn ℝ 2 f (Ioi 0)) : ContinuousOn (D f) (Ioi 0) := by
  have hf' : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := hf.deriv_of_isOpen isOpen_Ioi le_rfl
  exact (hf.continuousOn.sub (continuousOn_id.mul hf'.continuousOn)).sub
    ((continuousOn_id.pow 2).mul (hf'.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl))

private theorem linear_D (hf : ContDiffOn ℝ 2 f (Ioi 0)) (hg : ContDiffOn ℝ 2 g (Ioi 0))
    (a b : ℝ) (he : ∀ x : ℝ, 0 < x → u x = a * f x + b * g x) {x : ℝ} (hx : 0 < x) :
    D u x = a * D f x + b * D g x := by
  have h1 (y : ℝ) (hy : 0 < y) : deriv u y = a * deriv f y + b * deriv g y := by
    have h : u =ᶠ[𝓝 y] fun z => a * f z + b * g z := Filter.eventually_of_mem (Ioi_mem_nhds hy) (fun z hz => he z hz)
    rw [h.deriv_eq]
    exact (((diff_at hf hy).1.hasDerivAt.const_mul a).add
      ((diff_at hg hy).1.hasDerivAt.const_mul b)).deriv
  have h2 : deriv (deriv u) x = a * deriv (deriv f) x + b * deriv (deriv g) x := by
    have h : deriv u =ᶠ[𝓝 x] fun z => a * deriv f z + b * deriv g z :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) (fun z hz => h1 z hz)
    rw [h.deriv_eq]
    exact (((diff_at hf hx).2.hasDerivAt.const_mul a).add
      ((diff_at hg hx).2.hasDerivAt.const_mul b)).deriv
  unfold D
  rw [he x hx, h1 x hx, h2]
  ring

private theorem constant_of_zero {v : ℝ → ℝ}
    (hv : ∀ x : ℝ, 0 < x → HasDerivAt v 0 x) (x : ℝ) (hx : 0 < x) : v x = v 1 :=
  isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    (fun y hy => (hv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hv y hy).deriv) hx (show (0 : ℝ) < 1 from zero_lt_one)

private theorem coeff_nonneg (a b : ℝ) (h : ∀ t : ℝ, 0 < t → 0 < a + b*t) : 0 ≤ b := by
  by_contra! hb
  have ht := h ((|a|+1) / (-b)) (div_pos (by positivity) (neg_pos.mpr hb))
  rw [← mul_div_assoc, div_neg, mul_div_cancel_left₀ _ hb.ne] at ht
  linarith [le_abs_self a]

private theorem solve (hf : Member f) (hz : ∀ x : ℝ, 0 < x → D f x = 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ x : ℝ, 0 < x → f x = a / x + b*x := by
  let A (x : ℝ) := x * (f x - x * deriv f x)
  let B (x : ℝ) := (f x + x * deriv f x) / x
  have ha (x : ℝ) (hx : 0 < x) : HasDerivAt A 0 x := by
    obtain ⟨h,h'⟩ := diff_at hf.1 hx
    have h0 := hz x hx
    unfold D at h0
    convert! (hasDerivAt_id' x).mul (h.hasDerivAt.sub ((hasDerivAt_id' x).mul h'.hasDerivAt)) using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    linear_combination -h0
  have hb (x : ℝ) (hx : 0 < x) : HasDerivAt B 0 x := by
    obtain ⟨h,h'⟩ := diff_at hf.1 hx
    have h0 := hz x hx
    unfold D at h0
    convert! (h.hasDerivAt.add ((hasDerivAt_id' x).mul h'.hasDerivAt)).div
      (hasDerivAt_id' x) hx.ne' using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp
    linarith
  let a := A 1 / 2
  let b := B 1 / 2
  have he (x : ℝ) (hx : 0 < x) : f x = a / x + b*x := by
    unfold a b
    rw [← constant_of_zero ha x hx, ← constant_of_zero hb x hx]
    unfold A B
    field_simp
    ring
  have hp (t : ℝ) (ht : 0 < t) : 0 < a + b*t := by
    have hs := Real.sqrt_pos.mpr ht
    have h := mul_pos (hf.2 _ hs).1 hs
    rw [he _ hs, add_mul, div_mul_cancel₀ _ hs.ne', mul_assoc, ← sq, Real.sq_sqrt ht.le] at h
    exact h
  refine ⟨a,b,coeff_nonneg b a ?_,coeff_nonneg a b hp,he⟩
  intro t ht
  have h := mul_pos (hp _ (inv_pos.mpr ht)) ht
  rw [add_mul, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one, add_comm] at h
  exact h

/-- A point of strict slack permits a compactly supported two-sided perturbation. -/
theorem rigidity (hf : Member f) (he : Extreme f) (t : ℝ) (ht : 0 < t) : D f t = 0 := by
  by_contra hn
  have hdt := (hf.2 t ht).2.lt_of_ne (Ne.symm hn)
  let δ := min (f t) (D f t) / 2
  have hδ : 0 < δ := half_pos (lt_min (hf.2 t ht).1 hdt)
  have h1 : δ < f t := (half_lt_self (lt_min (hf.2 t ht).1 hdt)).trans_le (min_le_left _ _)
  have h2 : δ < D f t := (half_lt_self (lt_min (hf.2 t ht).1 hdt)).trans_le (min_le_right _ _)
  have hfc : ContinuousAt f t := hf.1.continuousOn.continuousAt (Ioi_mem_nhds ht)
  have hdc : ContinuousAt (D f) t := (continuous_D hf.1).continuousAt (Ioi_mem_nhds ht)
  have hmem : {x | 0 < x ∧ δ < f x ∧ δ < D f x} ∈ 𝓝 t :=
    inter_mem (Ioi_mem_nhds ht) (inter_mem (hfc (Ioi_mem_nhds h1)) (hdc (Ioi_mem_nhds h2)))
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem
  let p : ContDiffBump t := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  have hp : ContDiffOn ℝ 2 p (Ioi 0) := (p.contDiff (n := 2)).contDiffOn
  have hpc : ContinuousOn (fun y => |D p y|) (closedBall t r) :=
    (continuous_D hp).abs.mono (fun _ hy => (hr' hy).1)
  obtain ⟨z,_,hm⟩ := (isCompact_closedBall t r).exists_isMaxOn
    ⟨t,mem_closedBall_self hr.le⟩ hpc
  let ε := δ / (|D p z| + 2)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε * (|D p z| + 2) = δ := div_mul_cancel₀ _ (by positivity)
  have perturb (c : ℝ) (hc : |c| = ε) : Member (fun x => f x + c * p x) := by
    refine ⟨hf.1.add (contDiffOn_const.mul hp), fun x hx => ?_⟩
    dsimp only
    rw [linear_D (u := fun x => f x + c * p x) hf.1 hp 1 c (by intros; ring) hx, one_mul]
    by_cases h : x ∈ closedBall t r
    · obtain ⟨_,hf',hd'⟩ := hr' h
      have h3 : |c * p x| ≤ ε := by
        rw [abs_mul,hc,abs_of_nonneg p.nonneg]
        exact mul_le_of_le_one_right hε.le p.le_one
      have h4 : |c * D p x| ≤ ε * |D p z| := by
        rw [abs_mul,hc]
        exact mul_le_mul_of_nonneg_left (hm h) hε.le
      constructor
      · nlinarith [neg_le_abs (c * p x), mul_nonneg hε.le (abs_nonneg (D p z))]
      · nlinarith [neg_le_abs (c * D p x)]
    have ho : x ∉ tsupport p := by rw [p.tsupport_eq]; exact h
    have hpx := p.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr h)).le
    have hdx : D p x = 0 := by
      rw [D,hpx,deriv_of_notMem_tsupport ho,deriv_of_notMem_tsupport
        (show x ∉ tsupport (deriv p) from fun h => ho (tsupport_deriv_subset h))]
      ring
    simpa [hpx,hdx] using hf.2 x hx
  obtain ⟨c,_,hc⟩ := he _ _ (perturb ε (abs_of_pos hε))
    (perturb (-ε) (by rw [abs_neg, abs_of_pos hε])) (by intros; ring)
  have hpt : p (t+r) = 0 := p.zero_of_le_dist (by
    change r ≤ dist (t+r) t
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr])
  have ht' := add_pos ht hr
  have hc' := hc (t+r) ht'
  rw [hpt,mul_zero,add_zero] at hc'
  have hc1 : c = 1 := mul_right_cancel₀ (hf.2 _ ht').1.ne' (hc'.symm.trans (one_mul _).symm)
  have h0 := hc t ht
  rw [hc1,p.one_of_mem_closedBall (mem_closedBall_self p.rIn_pos.le)] at h0
  linarith

private theorem inv_smooth : ContDiffOn ℝ 2 (fun x : ℝ => x⁻¹) (Ioi 0) :=
  contDiffOn_id.inv (fun _ hx => ne_of_gt hx)

private theorem inv_D {x : ℝ} (hx : 0 < x) : D (fun t => t⁻¹) x = 0 := by
  have h2 := (((hasDerivAt_id' x).pow 2).inv (pow_ne_zero _ hx.ne')).neg
  rw [D,deriv_inv']
  erw [h2.deriv]
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring


private theorem basis_D (a b : ℝ) (h : ∀ x : ℝ, 0 < x → f x = a / x + b*x)
    {x : ℝ} (hx : 0 < x) : D f x = 0 := by
  rw [linear_D (u := f) inv_smooth contDiffOn_id a b
    (fun y hy => by simpa [div_eq_mul_inv] using h y hy) hx,inv_D hx]
  simp [D]

private theorem ray_member (a b : ℝ) (hp : ∀ x : ℝ, 0 < x → 0 < a/x + b*x) :
    Member (fun x => a/x + b*x) := by
  simp_rw [div_eq_mul_inv]
  refine ⟨(contDiffOn_const.mul inv_smooth).add (contDiffOn_const.mul contDiffOn_id), ?_⟩
  intro x hx
  dsimp only
  rw [← div_eq_mul_inv]
  exact ⟨hp x hx, (basis_D a b (f := fun y => a*y⁻¹ + b*y)
    (by intros; rw [div_eq_mul_inv]) hx).ge⟩

private theorem unique_coeff (a b c d : ℝ)
    (he : ∀ x : ℝ, 0 < x → a/x + b*x = c/x + d*x) : a = c ∧ b = d := by
  have h1 := he 1 one_pos
  have h2 := he 2 (by norm_num)
  constructor <;> linarith

private theorem extreme_of_axis (hf : Member f) (a b : ℝ)
    (he : ∀ x : ℝ, 0 < x → f x = a/x + b*x) (hab : a = 0 ∨ b = 0) : Extreme f := by
  intro g u hg hu hm
  have hz (x : ℝ) (hx : 0 < x) : D g x = 0 ∧ D u x = 0 := by
    let v := fun y => g y + u y
    have h1 := linear_D (u := v) hg.1 hu.1 1 1 (by intros; simp [v]) hx
    have h2 := linear_D (u := v) hf.1 hf.1 2 0 (fun y hy => by simpa [v] using hm y hy) hx
    rw [basis_D a b he hx] at h2
    constructor <;> linarith [(hg.2 x hx).2,(hu.2 x hx).2]
  obtain ⟨c,d,hc,hd,hg'⟩ := solve hg (fun x hx => (hz x hx).1)
  obtain ⟨p,q,hp,hq,hu'⟩ := solve hu (fun x hx => (hz x hx).2)
  have hcoef := unique_coeff (c+p) (d+q) (2*a) (2*b) (by
    intro x hx
    have h := hm x hx
    rw [hg' x hx, hu' x hx, he x hx] at h
    linear_combination h)
  refine ⟨g 1 / f 1, div_pos (hg.2 1 one_pos).1 (hf.2 1 one_pos).1, ?_⟩
  intro x hx
  rw [div_mul_eq_mul_div, eq_div_iff (hf.2 1 one_pos).1.ne', hg' x hx, hg' 1 one_pos,
    he x hx, he 1 one_pos]
  rcases hab with rfl | rfl
  · rw [show c = 0 by linarith [hcoef.1]]
    ring
  · rw [show d = 0 by linarith [hcoef.2]]
    ring

/-- All extreme rays on the open positive half-line. -/
theorem classification (hf : Member f) :
    Extreme f ↔ ∃ c : ℝ, 0 < c ∧
      ((∀ x : ℝ, 0 < x → f x = c/x) ∨ (∀ x : ℝ, 0 < x → f x = c*x)) := by
  constructor
  · intro he
    obtain ⟨a,b,ha,hb,h⟩ := solve hf (rigidity hf he)
    have hpos := (hf.2 1 one_pos).1
    rw [h 1 one_pos] at hpos
    rcases ha.eq_or_lt with ha | ha
    · subst a
      exact ⟨b,by simpa using hpos,Or.inr fun x hx => by simpa using h x hx⟩
    rcases hb.eq_or_lt with hb | hb
    · subst b
      exact ⟨a,by simpa using hpos,Or.inl fun x hx => by simpa using h x hx⟩
    obtain ⟨c,hc,hc'⟩ := he _ _ (ray_member (2*a) 0 (by
      intro x hx; simp only [zero_mul, add_zero]; positivity))
      (ray_member 0 (2*b) (by intro x hx; simp only [zero_div, zero_add]; positivity))
      (by intro x hx; rw [h x hx]; ring)
    have hh := unique_coeff (2*a) 0 (c*a) (c*b) (by
      intro x hx
      have ht := hc' x hx
      rw [h x hx] at ht
      linear_combination ht)
    exact ((mul_pos hc hb).ne hh.2).elim
  · rintro ⟨c,_,h|h⟩
    · exact extreme_of_axis hf c 0 (by intros x hx; simpa using h x hx) (Or.inr rfl)
    · exact extreme_of_axis hf 0 c (by intros x hx; simpa using h x hx) (Or.inl rfl)

/-- Even pointwise limits of nonnegative mixtures of arbitrary real powers
cannot represent the entire cone. The obstruction uses only three values. -/
theorem power_gap :
    ∃ f : ℝ → ℝ, Member f ∧ f ∉ closure {u : ℝ → ℝ | ∃ (n : ℕ) (w p : Fin n → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∀ x : ℝ, 0 < x → u x = ∑ i, w i * x ^ p i} := by
  let v (x : ℝ) := x / (1 + x^2)
  have den (x : ℝ) : 1 + x^2 ≠ 0 := by positivity
  have h1 : deriv v = fun x => (1 - x^2) / (1 + x^2)^2 := by
    funext x
    have h := (hasDerivAt_id' x).div ((hasDerivAt_const x (1 : ℝ)).add
      ((hasDerivAt_id' x).pow 2)) (den x)
    convert! h.deriv using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    ring
  refine ⟨v,⟨contDiffOn_id.div (contDiffOn_const.add (contDiffOn_id.pow 2))
    (fun x _ => den x), ?_⟩, ?_⟩
  · intro x hx
    refine ⟨div_pos hx (by positivity), ?_⟩
    have h := ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id' x).pow 2)).div
      (((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id' x).pow 2)).pow 2)
      (pow_ne_zero _ (den x))
    have hd : D v x = 8*x^3/(1+x^2)^3 := by
      rw [D,h1]
      erw [h.deriv]
      simp only [v, Pi.sub_apply, Pi.add_apply, Pi.pow_apply]
      field_simp
      ring
    rw [hd]
    positivity
  have closed : IsClosed {u : ℝ → ℝ | 2 * u 1 ≤ u 2 + u 2⁻¹} :=
    isClosed_le (by fun_prop) (by fun_prop)
  intro h
  have hv : 2 * v 1 ≤ v 2 + v 2⁻¹ := closure_minimal (by
    rintro u ⟨n,w,p,hw,hu⟩
    change 2 * u 1 ≤ u 2 + u 2⁻¹
    rw [hu 1 one_pos,hu 2 (by norm_num),hu 2⁻¹ (by norm_num),Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [Real.one_rpow, Real.inv_rpow (by norm_num)]
    have hp : 0 < (2 : ℝ) ^ p i := Real.rpow_pos_of_pos (by norm_num) _
    have he : 2 ≤ (2 : ℝ) ^ p i + ((2 : ℝ) ^ p i)⁻¹ := by
      apply le_of_mul_le_mul_right _ hp
      rw [add_mul,inv_mul_cancel₀ hp.ne']
      nlinarith [sq_nonneg ((2 : ℝ) ^ p i - 1)]
    nlinarith [mul_le_mul_of_nonneg_left he (hw i)]) closed h
  norm_num [v] at hv

end OMA.S_mo_249509.Rays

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

/-! ### Integral representation on the positive half-line

The limits of A and B give twice the coefficients of 1/x and x.
The density is only required to be continuous away from zero.
-/
noncomputable section
open MeasureTheory
namespace Representation
variable {h : ℝ → ℝ}

def A (f : ℝ → ℝ) (x : ℝ) := x * (f x - x * deriv f x)
def B (f : ℝ → ℝ) (x : ℝ) := (f x + x * deriv f x) / x
def W (h : ℝ → ℝ) (x : ℝ) := h x / x^2

theorem first (hf : ContDiffOn ℝ 2 f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (A f) (D f x) x ∧ HasDerivAt (B f) (-W (D f) x) x := by
  obtain ⟨u,v⟩ := diff_at hf hx
  have i := hasDerivAt_id' x
  constructor
  · convert! i.mul (u.hasDerivAt.sub (i.mul v.hasDerivAt)) using 1
    simp only [Pi.sub_apply, Pi.mul_apply]
    unfold D
    ring
  · convert! (u.hasDerivAt.add (i.mul v.hasDerivAt)).div i hx.ne' using 1
    simp only [Pi.add_apply, Pi.mul_apply]
    unfold W D
    field_simp
    ring

private theorem mono {g k : ℝ → ℝ} {s : Set ℝ} (hs : Convex ℝ s)
    (hd : ∀ x ∈ s, HasDerivAt g (k x) x) (hk : ∀ x ∈ s, 0 ≤ k x) :
    MonotoneOn g s := by
  apply monotoneOn_of_deriv_nonneg hs
  · exact fun x hx => (hd x hx).continuousAt.continuousWithinAt
  · exact fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hk x (interior_subset hx)

/-- The tangent bound 2 y f(y) ≤ A(x) + y² B(x) forces both coefficients to be nonnegative. -/
theorem signs (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ f x ∧ 0 ≤ D f x) {x : ℝ} (hx : 0 < x) :
    0 ≤ A f x ∧ 0 ≤ B f x := by
  have m : MonotoneOn (fun t => -B f t) (Ioi 0) :=
    mono (k := W (D f)) (convex_Ioi _) (fun t ht => by
      simpa using! (first hf ht).2.neg) (fun t ht => div_nonneg (hp t ht).2 (sq_nonneg _))
  let g := fun t => 2*t*f t - t^2*B f x
  let k := fun t => 2*t*(B f t - B f x)
  have dg (t : ℝ) (ht : 0 < t) : HasDerivAt g (k t) t := by
    have i := hasDerivAt_id' t
    convert! ((i.const_mul 2).mul (diff_at hf ht).1.hasDerivAt).sub
      ((i.pow 2).mul_const (B f x)) using 1
    unfold k B
    field_simp
    ring
  have bound (y : ℝ) (hy : 0 < y) : 0 ≤ A f x + y^2*B f x := by
    have e : g x = A f x := by unfold g A B; field_simp; ring
    have z : g y ≤ g x := by
      rcases le_total y x with l|l
      · have u := mono (k := k) (convex_Icc y x)
          (fun t ht => dg t (hy.trans_le ht.1)) (fun t ht =>
            mul_nonneg (mul_nonneg (by norm_num) (hy.le.trans ht.1))
              (sub_nonneg.mpr (neg_le_neg_iff.mp (m (hy.trans_le ht.1) hx ht.2))))
        exact u ⟨le_rfl,l⟩ ⟨l,le_rfl⟩ l
      · have u := mono (k := fun t => -k t) (convex_Icc x y)
          (fun t ht => (dg t (hx.trans_le ht.1)).neg) (fun t ht =>
            neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg (by norm_num) (hx.le.trans ht.1))
              (sub_nonpos.mpr (neg_le_neg_iff.mp (m hx (hx.trans_le ht.1) ht.1)))))
        exact neg_le_neg_iff.mp (u ⟨le_rfl,l⟩ ⟨l,le_rfl⟩ l)
    rw [e] at z
    dsimp [g] at z
    linarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hy.le) (hp y hy).1]
  have p (t : ℝ) (ht : 0 < t) : 0 ≤ A f x + t*B f x := by
    simpa [Real.sq_sqrt ht.le] using bound _ (Real.sqrt_pos.2 ht)
  constructor
  · by_contra! ha
    have h1 := p 1 one_pos
    have hb : 0 < B f x := by linarith
    have v := p (-A f x / (2*B f x)) (div_pos (neg_pos.mpr ha) (by positivity))
    field_simp at v
    linarith
  · by_contra! hb
    have h1 := p 1 one_pos
    have ha : 0 < A f x := by linarith
    have v := p (2*A f x / (-B f x)) (div_pos (by positivity) (neg_pos.mpr hb))
    rw [div_neg, neg_mul, div_mul_cancel₀ _ hb.ne] at v
    linarith

def FiniteData (h : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 0 < x → IntegrableOn h (Ioc 0 x) ∧ IntegrableOn (W h) (Ioi x)

def L (h : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, h t
def U (h : ℝ → ℝ) (x : ℝ) := ∫ t in Ioi x, W h t

private theorem lower (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ f x ∧ 0 ≤ D f x) (x : ℝ) (hx : 0 < x) :
    IntegrableOn (D f) (Ioc 0 x) ∧
    Tendsto (A f) (𝓝[>] 0) (𝓝 (A f x - L (D f) x)) := by
  have ii (y : ℝ) (hy : 0 < y) : IntervalIntegrable (D f) volume y x :=
    ContinuousOn.intervalIntegrable ((continuous_D hf).mono
      (show uIcc y x ⊆ Ioi 0 from fun t ht => (lt_min hy hx).trans_le ht.1))
  have eq (y : ℝ) (hy : 0 < y) : (∫ t in y..x, D f t) = A f x - A f y :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => (first hf ((lt_min hy hx).trans_le ht.1)).1) (ii y hy)
  let r := fun y : ℝ => if 0 < y then y else x
  have rt : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with y hy using (if_pos (show 0 < y from hy)).symm
  have int : IntegrableOn (D f) (Ioc 0 x) := by
    apply integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := A f x) _ rt
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
        with y hy hxy
      change 0 < y at hy
      change y < x at hxy
      simp only [r, if_pos hy]
      rw [show (∫ t in Ioc y x, ‖D f t‖) = ∫ t in Ioc y x, D f t from
        setIntegral_congr_fun measurableSet_Ioc (fun t ht =>
          Real.norm_of_nonneg (hp t (hy.trans ht.1)).2),
        ← intervalIntegral.integral_of_le hxy.le, eq y hy]
      exact sub_le_self _ (signs hf hp hy).1
    · intro y
      have hr : 0 < r y := by unfold r; split <;> assumption
      exact (ii _ hr).1
  refine ⟨int, ?_⟩
  have j := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 int
  have c : ContinuousOn (L (D f)) (uIcc 0 x) :=
    intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx.le).1 j |>.mono_set
        (by rw [uIcc_of_le hx.le]))
  have t : Tendsto (L (D f)) (𝓝[>] 0) (𝓝 0) := by
    have z := c 0 left_mem_uIcc
    unfold ContinuousWithinAt at z
    rw [show L (D f) 0 = 0 by simp [L]] at z
    apply z.mono_left
    apply nhdsWithin_le_of_mem
    rw [uIcc_of_le hx.le]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hx)]
      with y hy hxy using ⟨le_of_lt hy, le_of_lt hxy⟩
  have tt := (tendsto_const_nhds (x := A f x - L (D f) x)).add t
  rw [add_zero] at tt
  apply tt.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have w := intervalIntegral.integral_add_adjacent_intervals
    (j.trans (ii y hy).symm) (ii y hy)
  rw [eq y hy] at w
  unfold L
  linarith

def formula (h : ℝ → ℝ) (a b x : ℝ) :=
  a/x + b*x + L h x/(2*x) + x/2*U h x

def Solution (f h : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 ≤ f x ∧ D f x = h x

def Admissible (h : ℝ → ℝ) : Prop :=
  IntegrableOn h (Ioc 0 1) ∧ IntegrableOn (W h) (Ioi 1)

/-- The two endpoint limits and convergent integrals recover every nonnegative solution. -/
theorem representation (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hp : ∀ x : ℝ, 0 < x → 0 ≤ f x ∧ 0 ≤ D f x) :
    FiniteData (D f) ∧ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      Tendsto (A f) (𝓝[>] 0) (𝓝 (2*a)) ∧ Tendsto (B f) atTop (𝓝 (2*b)) ∧
      ∀ x : ℝ, 0 < x → f x = formula (D f) a b x := by
  let v := fun t : ℝ => B f (max 1 t)
  have mx (t : ℝ) : 0 < max 1 t := lt_of_lt_of_le one_pos (le_max_left _ _)
  have m : MonotoneOn (fun t => -B f t) (Ioi 0) :=
    mono (k := W (D f)) (convex_Ioi _) (fun t ht => by
      simpa using! (first hf ht).2.neg) (fun t ht => div_nonneg (hp t ht).2 (sq_nonneg _))
  have av : Antitone v := fun s t st =>
    neg_le_neg_iff.mp (m (mx s) (mx t) (max_le_max le_rfl st))
  have bv : BddBelow (range v) := ⟨0, by
    rintro _ ⟨t,rfl⟩
    exact (signs hf hp (mx t)).2⟩
  let b := ⨅ t, v t
  have tb : Tendsto (B f) atTop (𝓝 b) := by
    apply (tendsto_atTop_ciInf av bv).congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    simp [v, max_eq_right ht]
  have up (x : ℝ) (hx : 0 < x) :
      IntegrableOn (W (D f)) (Ioi x) ∧ U (D f) x = B f x - b := by
    have d : ∀ t ∈ Ici x, HasDerivAt (fun y => -B f y) (W (D f) t) t :=
      fun t ht => by simpa using! (first hf (hx.trans_le ht)).2.neg
    have p : ∀ t ∈ Ioi x, 0 ≤ W (D f) t :=
      fun t ht => div_nonneg (hp t (hx.trans ht)).2 (sq_nonneg _)
    refine ⟨integrableOn_Ioi_deriv_of_nonneg' d p tb.neg, ?_⟩
    unfold U
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' d p tb.neg]
    ring
  let a := A f 1 - L (D f) 1
  have ta : Tendsto (A f) (𝓝[>] 0) (𝓝 a) := (lower hf hp 1 one_pos).2
  have pa : 0 ≤ a := ge_of_tendsto ta
    (eventually_mem_nhdsWithin.mono fun _ ht => (signs hf hp ht).1)
  have pb : 0 ≤ b := ge_of_tendsto tb
    ((eventually_gt_atTop (0:ℝ)).mono fun _ ht => (signs hf hp ht).2)
  refine ⟨fun x hx => ⟨(lower hf hp x hx).1,(up x hx).1⟩,
    a/2,b/2,by positivity,by positivity,by rw [show 2*(a/2) = a by ring]; exact ta,by rw [show 2*(b/2) = b by ring]; exact tb,?_⟩
  intro x hx
  have e := tendsto_nhds_unique ta (lower hf hp x hx).2
  unfold formula
  rw [(up x hx).2, e]
  unfold A B
  field_simp
  ring

private theorem wc (hc : ContinuousOn h (Ioi 0)) : ContinuousOn (W h) (Ioi 0) :=
  hc.div (continuousOn_id.pow 2) (fun _ ht => pow_ne_zero _ (ne_of_gt ht))

theorem extend_data (hc : ContinuousOn h (Ioi 0)) (hi : Admissible h) :
    FiniteData h := by
  intro x hx
  have j : IntervalIntegrable h volume 1 x :=
    ContinuousOn.intervalIntegrable (hc.mono (fun _ ht => (lt_min one_pos hx).trans_le ht.1))
  have k : IntervalIntegrable (W h) volume x 1 :=
    ContinuousOn.intervalIntegrable ((wc hc).mono (fun _ ht => (lt_min hx one_pos).trans_le ht.1))
  refine ⟨(((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hi.1).trans j).1, ?_⟩
  apply (k.1.union hi.2).mono_set
  intro t ht
  rcases le_or_gt t 1 with l|l
  · exact Or.inl ⟨ht,l⟩
  · exact Or.inr l

private theorem primitives (hc : ContinuousOn h (Ioi 0)) (hi : FiniteData h)
    (x : ℝ) (hx : 0 < x) :
    HasDerivAt (L h) (h x) x ∧ HasDerivAt (U h) (-W h x) x := by
  refine ⟨intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 (hi x hx).1)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (hc.continuousAt (Ioi_mem_nhds hx)), ?_⟩
  have d := intervalIntegral.integral_hasDerivAt_right
    (show IntervalIntegrable (W h) volume x x from IntervalIntegrable.refl)
    ((wc hc).stronglyMeasurableAtFilter isOpen_Ioi x hx)
    ((wc hc).continuousAt (Ioi_mem_nhds hx))
  apply (d.neg.const_add (U h x)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp only [U, Pi.neg_apply, ← intervalIntegral.integral_Ioi_sub_Ioi' (hi x hx).2 (hi y hy).2]
  ring

def slope (h : ℝ → ℝ) (a b x : ℝ) :=
  -(2*a + L h x)/(2*x^2) + b + U h x/2

def curvature (h : ℝ → ℝ) (a x : ℝ) :=
  (2*a + L h x)/x^3 - W h x

private theorem derivatives (hc : ContinuousOn h (Ioi 0)) (hi : FiniteData h)
    (a b x : ℝ) (hx : 0 < x) :
    HasDerivAt (formula h a b) (slope h a b x) x ∧
    HasDerivAt (slope h a b) (curvature h a x) x := by
  obtain ⟨l,u⟩ := primitives hc hi x hx
  have i := hasDerivAt_id' x
  constructor
  · convert! ((((hasDerivAt_const x a).div i hx.ne').add (i.const_mul b)).add
      (l.div (i.const_mul 2) (by positivity))).add ((i.div_const 2).mul u) using 1
    simp only [slope, W]
    field_simp
    ring
  · convert! ((((l.const_add (2*a)).neg.div ((i.pow 2).const_mul 2)
      (by change (2:ℝ)*x^2 ≠ 0; positivity)).add_const b).add (u.div_const 2)) using 1
    simp only [Pi.pow_apply, Pi.neg_apply, curvature, W]
    field_simp
    ring

/-- The integral formula gives a nonnegative C² solution for every pair of nonnegative coefficients. -/
theorem construct (hc : ContinuousOn h (Ioi 0)) (hp : ∀ x : ℝ, 0 < x → 0 ≤ h x)
    (hi : Admissible h) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Solution (formula h a b) h := by
  have fi := extend_data hc hi
  have d := derivatives hc fi a b
  have e : EqOn (deriv (formula h a b)) (slope h a b) (Ioi 0) :=
    fun x hx => (d x hx).1.deriv
  have dd (x : ℝ) (hx : 0 < x) : HasDerivAt (deriv (formula h a b)) (curvature h a x) x :=
    (d x hx).2.congr_of_eventuallyEq (e.eventuallyEq_of_mem (Ioi_mem_nhds hx))
  constructor
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (d x hx).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi,
      contDiffOn_zero]
    refine ⟨fun x hx => (dd x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have cl : ContinuousOn (L h) (Ioi 0) :=
      fun x hx => (primitives hc fi x hx).1.continuousAt.continuousWithinAt
    have cc : ContinuousOn (curvature h a) (Ioi 0) :=
      ((continuousOn_const.add cl).div (continuousOn_id.pow 3)
        (fun _ ht => pow_ne_zero _ (ne_of_gt ht))).sub (wc hc)
    exact cc.congr fun x hx => (dd x hx).deriv
  · intro x hx
    constructor
    · have pl : 0 ≤ L h x := by
        unfold L
        rw [intervalIntegral.integral_of_le hx.le]
        exact setIntegral_nonneg measurableSet_Ioc (fun t ht => hp t ht.1)
      have pu : 0 ≤ U h x := setIntegral_nonneg measurableSet_Ioi
        (fun t ht => div_nonneg (hp t (hx.trans ht)) (sq_nonneg _))
      unfold formula
      positivity
    · unfold D
      rw [(dd x hx).deriv, e hx]
      unfold formula slope curvature W
      field_simp
      ring

/-- For continuous nonnegative h, existence is equivalent to integrability of h on (0,1]
and of h(x)/x² on (1,∞). -/
theorem criterion (hc : ContinuousOn h (Ioi 0)) (hp : ∀ x : ℝ, 0 < x → 0 ≤ h x) :
    (∃ f, Solution f h) ↔ Admissible h := by
  constructor
  · rintro ⟨f,hf,hs⟩
    have p (x : ℝ) (hx : 0 < x) : 0 ≤ f x ∧ 0 ≤ D f x :=
      ⟨(hs x hx).1, (hs x hx).2.symm ▸ hp x hx⟩
    obtain ⟨i,j⟩ := (representation hf p).1 1 one_pos
    exact ⟨i.congr_fun (fun x hx => (hs x hx.1).2) measurableSet_Ioc,
      j.congr_fun (fun x hx => by unfold W; rw [(hs x (one_pos.trans hx)).2]) measurableSet_Ioi⟩
  · exact fun hi => ⟨_, construct hc hp hi le_rfl le_rfl⟩

theorem unique {a b c d : ℝ}
    (e : ∀ x : ℝ, 0 < x → formula h a b x = formula h c d x) :
    a = c ∧ b = d := by
  have u := e 1 one_pos
  have v := e 2 (by norm_num)
  unfold formula at u v
  constructor <;> linarith

/-- Specialization to the strictly positive cone used in the extreme ray classification. -/
theorem member_representation (hf : Member f) :
    ContinuousOn (D f) (Ioi 0) ∧ Admissible (D f) ∧
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ x : ℝ, 0 < x → f x = formula (D f) a b x := by
  obtain ⟨i,a,b,ha,hb,_,_,e⟩ :=
    representation hf.1 (fun x hx => ⟨(hf.2 x hx).1.le,(hf.2 x hx).2⟩)
  exact ⟨continuous_D hf.1,i 1 one_pos,a,b,ha,hb,e⟩


/-- The density is only prescribed on the positive half-line. -/
theorem all_solutions (hp : ∀ x : ℝ, 0 < x → 0 ≤ h x) (hs : Solution f h) :
    ∃! p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
      ∀ x : ℝ, 0 < x → f x = formula h p.1 p.2 x := by
  have e (x : ℝ) (hx : 0 < x) := (hs.2 x hx).2
  obtain ⟨_,a,b,ha,hb,_,_,r⟩ := representation hs.1 (fun x hx =>
    ⟨(hs.2 x hx).1, by rw [e x hx]; exact hp x hx⟩)
  have q (x : ℝ) (hx : 0 < x) : f x = formula h a b x := by
    have l : L (D f) x = L h x := by
      unfold L
      rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht => e t ht.1
    have u : U (D f) x = U h x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      unfold W
      rw [e t (hx.trans ht)]
    rw [r x hx]
    unfold formula
    rw [l,u]
  refine ⟨(a,b), ⟨ha,hb,q⟩, ?_⟩
  rintro ⟨c,d⟩ ⟨_,_,s⟩
  have z := unique (a := c) (b := d) (c := a) (d := b) (h := h)
    (fun x hx => (s x hx).symm.trans (q x hx))
  exact Prod.ext z.1 z.2

end Representation
end
end OMA.S_mo_249509.Rays

import OMAReductions.R_aist_ovals_problem_benguria_loss_R2

-- Credit: @longvvy

/- Based on D. Suragan, A Proof of the Ovals Conjecture, arXiv:2611.31665.
   We vary the time of switching from the given radius to the harmonic
   radius. This only needs the two explicit solutions of the reference
   scalar equation. -/

noncomputable section
open Real Set Function intervalIntegral MeasureTheory Filter Topology
namespace OvalArc

private lemma inc {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (d : ∀ t ∈ Icc a b, ∃ v, HasDerivAt f v t ∧ 0 ≤ v) : f a ≤ f b := by
  have hd (t) (ht : t ∈ Icc a b) := (d t ht).choose_spec.1
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (f := f) _ _ _
    (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
  · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hd t (interior_subset ht)).deriv]
    exact (d t (interior_subset ht)).choose_spec.2

private lemma rise {f : ℝ → ℝ} {a b : ℝ} (h : a < b) (cf : Continuous f)
    (d : ∀ t ∈ Ioo a b, ∃ v, HasDerivAt f v t ∧ 0 < v) : f a < f b := by
  apply strictMonoOn_of_deriv_pos (convex_Icc a b) cf.continuousOn _
    (left_mem_Icc.mpr h.le) (right_mem_Icc.mpr h.le) h
  rw [interior_Icc]
  intro t ht
  obtain ⟨v, hv, hp⟩ := d t ht
  rwa [hv.deriv]

private lemma prim {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (fun x => ∫ s in a..x, f s) (f t) t :=
  integral_hasDerivAt_right (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _)
    hf.continuousAt

private lemma cst {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f 0 t) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) x y

private lemma cont {f g : ℝ → ℝ} (h : ∀ t, HasDerivAt f (g t) t) : Continuous f :=
  continuous_iff_continuousAt.mpr fun t => (h t).continuousAt


structure Path (c : ℝ) where
  r : ℝ → ℝ
  v : ℝ → ℝ
  z : ℝ → ℝ
  w : ℝ → ℝ
  pos : ∀ t, 0 < r t
  dr : ∀ t, HasDerivAt r (v t) t
  dv : ∀ t, HasDerivAt v ((z t ^ 2 - r t ^ 2) / r t) t
  dz : ∀ t, HasDerivAt z ((-c * sin (w t) - v t * z t) / r t) t
  dw : ∀ t, HasDerivAt w (z t / r t) t
  start : w 0 = 0
  spin : ∀ t, 0 < z t

namespace Path
variable {c : ℝ} (A : Path c)
def E := A.r 0 ^ 2 + A.v 0 ^ 2 + A.z 0 ^ 2
def u (t : ℝ) := √(A.r t) * cos (A.w t / 2)
def p (t : ℝ) := √(A.r t) * (A.v t * cos (A.w t / 2) - A.z t * sin (A.w t / 2))
def a (t : ℝ) := 1 / (2 * A.r t)
lemma ca : Continuous A.a := by
  exact continuous_const.div (continuous_const.mul (cont A.dr)) fun t =>
    mul_ne_zero two_ne_zero (A.pos t).ne'
lemma pa (t : ℝ) : 0 < A.a t := by
  unfold a
  have := A.pos t
  positivity
lemma mono : StrictMono A.w := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(A.dw t).deriv]
  exact div_pos (A.spin t) (A.pos t)
lemma energy (t : ℝ) :
    A.r t ^ 2 + A.v t ^ 2 + A.z t ^ 2 + 2*c*(1 - cos (A.w t)) = A.E := by
  let f := fun x => A.r x ^ 2 + A.v x ^ 2 + A.z x ^ 2 + 2*c*(1 - cos (A.w x))
  have h (x) : HasDerivAt f 0 x := by
    have hx := (A.pos x).ne'
    apply (((((A.dr x).fun_pow 2).fun_add ((A.dv x).fun_pow 2)).fun_add ((A.dz x).fun_pow 2)).fun_add
      ((((A.dw x).cos).const_sub 1).const_mul (2*c))).congr_deriv
    norm_num
    field_simp
    ring
  simpa [f, A.start, E] using cst h t 0

lemma du (t : ℝ) : HasDerivAt A.u (A.a t * A.p t) t := by
  have hr := A.pos t
  have hs := sqrt_pos.mpr hr
  have h := ((A.dr t).sqrt hr.ne').fun_mul ((A.dw t).div_const 2).cos
  apply h.congr_deriv
  unfold a p
  field_simp
  rw [sq_sqrt hr.le]
  ring

private lemma half (w : ℝ) : sin w * sin (w/2) = (1-cos w) * cos (w/2) := by
  have h : 2 * (w/2) = w := by ring
  have h₁ := sin_two_mul (w/2)
  have h₂ := cos_two_mul' (w/2)
  rw [h] at h₁ h₂
  rw [h₁, h₂]
  linear_combination cos (w/2) * sin_sq_add_cos_sq (w/2)

private lemma alg (r s v z w c e : ℝ) (hr : 0 < r) (hs : 0 < s)
    (h : s^2 = r) (he : r^2 + v^2 + z^2 + 2*c*(1-cos w) = e) :
    v / (2*s) * (v*cos (w/2)-z*sin (w/2)) +
    s * (((z^2-r^2)/r*cos (w/2) + v*(-sin (w/2)*(z/r/2))) -
    ((-c*sin w-v*z)/r*sin (w/2) + z*(cos (w/2)*(z/r/2)))) =
    1 / (2*r) * (e-3*r^2) * (s*cos (w/2)) := by
  rw [← he]
  field_simp
  simp only [h]
  linear_combination 2*c*r * (half w)

lemma dp (t : ℝ) : HasDerivAt A.p (A.a t * (A.E - 3*A.r t^2) * A.u t) t := by
  have hr := A.pos t
  have hd := (A.dw t).div_const 2
  apply (((A.dr t).sqrt hr.ne').fun_mul (((A.dv t).fun_mul hd.cos).sub
    ((A.dz t).fun_mul hd.sin))).congr_deriv
  exact alg _ _ _ _ _ _ _ hr (sqrt_pos.mpr hr) (sq_sqrt hr.le) (A.energy t)

lemma cu : Continuous A.u := cont A.du
lemma cp : Continuous A.p := cont A.dp
lemma u0 : A.u 0 = √(A.r 0) := by simp [u, A.start]
lemma p0 : A.p 0 = √(A.r 0) * A.v 0 := by simp [p, A.start]
lemma mass (t : ℝ) : A.a t * A.u t ^ 2 = (1 + cos (A.w t)) / 4 := by
  have h := cos_two_mul (A.w t/2)
  rw [show 2*(A.w t/2) = A.w t by ring] at h
  unfold a u
  rw [mul_pow, sq_sqrt (A.pos t).le, h]
  have := A.pos t
  field_simp
  ring
end Path

-- A scalar differential inequality with an integrating factor.
private lemma barrier {f b : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hb : Continuous b)
    (hf : 0 ≤ f 0) (h : ∀ t ∈ Icc 0 x, ∃ d, HasDerivAt f d t ∧ b t * f t ≤ d) :
    0 ≤ f x := by
  let g := fun t => exp (-(∫ s in (0:ℝ)..t, b s))
  have hpos (t) : 0 < g t := exp_pos _
  have H : g 0 * f 0 ≤ g x * f x := by
    apply inc (f := fun t => g t * f t) hx
    intro t ht
    obtain ⟨d,hd,hl⟩ := h t ht
    refine ⟨_, ((prim hb 0 t).neg.exp).fun_mul hd, ?_⟩
    change 0 ≤ g t * -b t * f t + g t * d
    linarith [mul_nonneg (hpos t).le (sub_nonneg.mpr hl)]
  exact nonneg_of_mul_nonneg_right ((mul_nonneg (hpos 0).le hf).trans H) (hpos x)

private lemma safe {f : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x) (cf : Continuous f)
    (hf : 0 ≤ f 0) (h : ∀ t ∈ Icc 0 x, f t < 0 → 0 ≤ deriv f t)
    (df : Differentiable ℝ f) : 0 ≤ f x := by
  by_contra! he
  obtain ⟨b, ⟨hb,hb'⟩, hm⟩ := (isCompact_Icc.inter_right
    (isClosed_le continuous_const cf)).exists_isMaxOn
    ⟨0,left_mem_Icc.mpr hx,hf⟩ continuous_id.continuousOn
  have hh : f b ≤ f x := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc b x) cf.continuousOn df.differentiableOn _
      (left_mem_Icc.mpr hb.2) (right_mem_Icc.mpr hb.2) hb.2
    rw [interior_Icc]
    intro t ht
    have ht' := show t ∈ Icc 0 x from ⟨hb.1.trans ht.1.le,ht.2.le⟩
    exact h t ht' (lt_of_not_ge fun ht0 => ht.1.not_ge (hm ⟨ht',ht0⟩))
  exact he.not_ge (hb'.trans hh)

structure Sol (a q : ℝ → ℝ) (e : ℝ) where
  y : ℝ → ℝ
  p : ℝ → ℝ
  dy : ∀ t, HasDerivAt y (a t * p t) t
  dp : ∀ t, HasDerivAt p (a t * (e - q t) * y t) t

namespace Sol
variable {a q : ℝ → ℝ} {e : ℝ} (Y Z : Sol a q e)
lemma cy : Continuous Y.y := cont Y.dy
lemma cp : Continuous Y.p := cont Y.dp

lemma wr (t : ℝ) :
    Y.y t * Z.p t - Y.p t * Z.y t = Y.y 0 * Z.p 0 - Y.p 0 * Z.y 0 := by
  apply cst (f := fun s => Y.y s * Z.p s - Y.p s * Z.y s) _ t 0
  intro s
  apply (((Y.dy s).fun_mul (Z.dp s)).sub ((Y.dp s).fun_mul (Z.dy s))).congr_deriv
  ring

lemma slope {x : ℝ} (hx : 0 ≤ x) (ca : Continuous a)
    (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 ≤ q t) (he : 0 ≤ e)
    (hy : ∀ t ∈ Icc 0 x, 0 ≤ Y.y t) (h0 : Y.p 0 ≤ √e * Y.y 0) :
    Y.p x ≤ √e * Y.y x := by
  apply sub_nonneg.mp
  apply barrier (f := fun t => √e * Y.y t - Y.p t) hx
    (show Continuous (fun t => -√e * a t) from continuous_const.mul ca) (sub_nonneg.mpr h0)
  intro t ht
  refine ⟨_, ((Y.dy t).const_mul _).sub (Y.dp t), ?_⟩
  linear_combination -(a t * Y.y t) * (sq_sqrt he) + mul_nonneg
    (mul_nonneg (ha t).le (hq t)) (hy t ht)

-- While Z is negative, the differences Z - Y' and Z' - E Y
-- form a cooperative system (primes in the rescaled time).
lemma compare {x : ℝ} (hx : 0 ≤ x) (ca : Continuous a)
    (ha : ∀ t, 0 < a t) (hq : ∀ t, 0 ≤ q t) (he : 0 ≤ e)
    (hy : ∀ t ∈ Icc 0 x, 0 ≤ Y.y t) (hz : ∀ t ∈ Icc 0 x, Z.y t ≤ 0)
    (h0 : Z.y 0 = Y.p 0) (h1 : Z.p 0 = e * Y.y 0) : Y.p x ≤ Z.y x := by
  let f := fun t => Z.y t - Y.p t
  let g := fun t => Z.p t - e * Y.y t
  have h (s) (hs : s ∈ Icc 0 x) : 0 ≤ √e * f s + g s := by
    apply barrier (f := fun t => √e * f t + g t) hs.1
      (show Continuous (fun t => √e * a t) from continuous_const.mul ca)
    · simp [f,g,h0,h1]
    intro t ht
    have ht' : t ∈ Icc 0 x := ⟨ht.1,ht.2.trans hs.2⟩
    refine ⟨_, ((((Z.dy t).sub (Y.dp t)).const_mul (√e))).add
      ((Z.dp t).sub ((Y.dy t).const_mul e)), ?_⟩
    dsimp [f,g]
    have hu := mul_nonneg (mul_nonneg (ha t).le (hq t))
      (sub_nonneg.mpr ((hz t ht').trans (mul_nonneg (sqrt_nonneg e) (hy t ht'))))
    linear_combination (a t * (Z.y t - Y.p t)) * (sq_sqrt he) + hu
  apply sub_nonneg.mp
  apply barrier (f := f) hx (show Continuous (fun t => -√e * a t) from continuous_const.mul ca)
  · simp [f,h0]
  intro t ht
  refine ⟨_, (Z.dy t).sub (Y.dp t), ?_⟩
  have hu := mul_nonneg (ha t).le (add_nonneg (h t ht) (mul_nonneg (hq t) (hy t ht)))
  dsimp [f,g] at *
  linarith only [hu]

lemma ratio (b : ℝ) (h : 0 ≤ b * (Y.y 0 * Z.p 0 - Y.p 0 * Z.y 0)) (ha : ∀ t, 0 < a t)
    {x s : ℝ} (hs : s ≤ x) (hy : ∀ t ∈ Icc s x, 0 < Y.y t) :
    b * Z.y s / Y.y s ≤ b * Z.y x / Y.y x := by
  apply inc (f := fun t => b * Z.y t / Y.y t) hs
  intro t ht
  refine ⟨_, ((Z.dy t).const_mul b).fun_div (Y.dy t) (hy t ht).ne', div_nonneg ?_ (sq_nonneg _)⟩
  rw [← Y.wr Z t] at h
  linarith only [mul_nonneg (ha t).le h]

variable (V : Sol a q e)

lemma initial_negative {x : ℝ} (ha : ∀ t, 0 < a t) (he : 0 ≤ e)
    (y0 : 0 < Y.y 0) (z0 : Z.y 0 = Y.p 0) (zp : Z.p 0 = e * Y.y 0)
    (v0 : V.y 0 = 0) (vp : V.p 0 = 1) (bound : Y.p 0 ≤ √e * Y.y 0)
    (hx : 0 < x) (hv : ∀ t ∈ Ioc 0 x, 0 < V.y t) (yx : 0 < Y.y x) (zx : Z.y x < 0) :
    (∀ t ∈ Icc 0 x, 0 ≤ Y.y t) ∧ (∀ t ∈ Icc 0 x, Z.y t ≤ 0) := by
  have hy (s) (hs : s ∈ Icc 0 x) : 0 < Y.y s := by
    rcases hs.1.eq_or_lt with h|h
    · rw [← h]; exact y0
    by_contra! hbad
    have hh := V.ratio Y (-1) (by rw [v0,vp]; linarith) ha hs.2
      (fun t ht => hv t ⟨h.trans_le ht.1,ht.2⟩)
    simp only [neg_one_mul, neg_div, neg_le_neg_iff] at hh
    exact (div_pos yx (hv _ ⟨hx,le_rfl⟩)).not_ge
      (hh.trans (div_nonpos_of_nonpos_of_nonneg hbad (hv _ ⟨h,hs.2⟩).le))
  refine ⟨fun s hs => (hy s hs).le, ?_⟩
  intro s hs
  by_cases hd : 0 ≤ Y.y 0 * Z.p 0 - Y.p 0 * Z.y 0
  · have hh := Y.ratio Z 1 (by rwa [one_mul]) ha hs.2 (fun t ht => hy t ⟨hs.1.trans ht.1,ht.2⟩)
    simp only [one_mul] at hh
    exact (show ∀ z : ℝ, z / Y.y s ≤ 0 → z ≤ 0 from fun z hz => by
      simpa using (div_le_iff₀ (hy s hs)).mp hz) _
      (hh.trans (div_nonpos_of_nonpos_of_nonneg zx.le yx.le))
  have hp : Y.p 0 ≤ 0 := by
    by_contra! H
    have H' := pow_le_pow_left₀ H.le bound 2
    rw [mul_pow,sq_sqrt he] at H'
    rw [zp,z0] at hd
    nlinarith
  have hr : Z.y s / Y.y s ≤ Z.y 0 / Y.y 0 := by
    have H := Y.ratio Z (-1) (by linarith) ha hs.1
      (fun t ht => hy t ⟨ht.1,ht.2.trans hs.2⟩)
    simpa only [neg_one_mul, neg_div, neg_le_neg_iff] using H
  rw [z0] at hr
  exact (show ∀ z : ℝ, z / Y.y s ≤ 0 → z ≤ 0 from fun z hz => by
      simpa using (div_le_iff₀ (hy s hs)).mp hz) _
    (hr.trans (div_nonpos_of_nonpos_of_nonneg hp y0.le))

lemma kernel {d : ℝ} (hd : 0 < d) (ca : Continuous a) (ha : ∀ t, 0 < a t)
    (hq : ∀ t, 0 ≤ q t) (he : 0 ≤ e)
    (y0 : 0 < Y.y 0) (z0 : Z.y 0 = Y.p 0) (zp : Z.p 0 = e * Y.y 0)
    (v0 : V.y 0 = 0) (vp : V.p 0 = 1) (bound : Y.p 0 ≤ √e * Y.y 0)
    (hv : ∀ t ∈ Ioo 0 d, 0 < V.y t) (ye : Y.y d ≤ 0) :
    0 ≤ Y.y 0 ^ 2 + ∫ t in (0:ℝ)..d, 2 * a t * max (Y.y t) 0 * Z.y t := by
  let f := fun t => 2 * a t * max (Y.y t) 0 * Z.y t
  have cf : Continuous f := ((continuous_const.mul ca).mul (Y.cy.max continuous_const)).mul Z.cy
  let g := fun x => Y.y 0 ^ 2 + ∫ t in (0:ℝ)..x, f t
  have dg (x) : HasDerivAt g (f x) x := (prim cf 0 x).const_add _
  have g0 : g 0 = Y.y 0 ^ 2 := by simp [g]
  apply safe (f := g) hd.le (cont dg) (by rw [g0]; positivity) _ (fun t => (dg t).differentiableAt)
  intro x hx hn
  rw [(dg x).deriv]
  by_contra! hbad
  have hy : 0 < Y.y x := by
    by_contra! h
    simp [f,max_eq_right h] at hbad
  have hz : Z.y x < 0 := by
    by_contra! h
    exact hbad.not_ge (mul_nonneg (mul_nonneg (by have := ha x; positivity)
      (le_max_right _ _)) h)
  have h₀ : 0 < x := lt_of_le_of_ne hx.1 (by rintro rfl; rw [g0] at hn; exact hn.not_ge (sq_nonneg _))
  have h₁ : x < d := lt_of_le_of_ne hx.2 (by rintro rfl; exact hy.not_ge ye)
  obtain ⟨hy',hz'⟩ := Y.initial_negative Z V ha he y0 z0 zp v0 vp bound h₀
    (fun t ht => hv t ⟨ht.1,ht.2.trans_lt h₁⟩) hy hz
  have H := inc (f := fun s => g s - Y.y s ^ 2) hx.1 (by
    intro t ht
    refine ⟨_, (dg t).sub ((Y.dy t).fun_pow 2), ?_⟩
    have h := Y.compare Z ht.1 ca ha hq he
      (fun u hu => hy' u ⟨hu.1,hu.2.trans ht.2⟩)
      (fun u hu => hz' u ⟨hu.1,hu.2.trans ht.2⟩) z0 zp
    simp only [f,max_eq_left (hy' t ht), Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith only [mul_nonneg (mul_nonneg (ha t).le (hy' t ht)) (sub_nonneg.mpr h)])
  rw [g0] at H
  nlinarith only [H, hn, sq_nonneg (Y.y x)]
end Sol

structure Ref extends Path 0 where
  turn : ∀ t, w (t + π) = w t + π

namespace Ref
variable (B : Ref)
def k := B.r 0 * B.z 0
lemma pk : 0 < B.k := mul_pos (B.pos _) (B.spin _)
def V (t : ℝ) := √(B.r t) * sin (B.w t / 2)
def Q (t : ℝ) := √(B.r t) * (B.v t * sin (B.w t / 2) + B.z t * cos (B.w t / 2))
lemma dV (t : ℝ) : HasDerivAt B.V (B.a t * B.Q t) t := by
  have hr := B.pos t
  have hs := sqrt_pos.mpr hr
  apply (((B.dr t).sqrt hr.ne').fun_mul ((B.dw t).div_const 2).sin).congr_deriv
  unfold Path.a Q
  field_simp
  rw [sq_sqrt hr.le]
  ring
lemma dQ (t : ℝ) : HasDerivAt B.Q (B.a t * (B.E - 3*B.r t^2) * B.V t) t := by
  have hr := B.pos t
  have hs := sqrt_pos.mpr hr
  have hd := (B.dw t).div_const 2
  apply (((B.dr t).sqrt hr.ne').fun_mul (((B.dv t).fun_mul hd.sin).fun_add
    ((B.dz t).fun_mul hd.cos))).congr_deriv
  have he := B.energy t
  rw [← he]
  unfold Path.a V
  simp only [mul_zero,zero_mul,neg_zero,zero_sub,add_zero]
  field_simp
  rw [sq_sqrt hr.le]
  ring
lemma cV : Continuous B.V := cont B.dV
lemma cQ : Continuous B.Q := cont B.dQ
lemma det (t : ℝ) : B.u t * B.Q t - B.p t * B.V t = B.k := by
  let U : Sol B.a (fun s => 3*B.r s^2) B.E := ⟨B.u,B.p,B.du,B.dp⟩
  let W : Sol B.a (fun s => 3*B.r s^2) B.E := ⟨B.V,B.Q,B.dV,B.dQ⟩
  have h := U.wr W t
  change B.u t * B.Q t - B.p t * B.V t = B.u 0 * B.Q 0 - B.p 0 * B.V 0 at h
  rw [h,B.u0]
  simp [Q,V,B.start,k,← mul_assoc,← sq,sq_sqrt (B.pos 0).le]

def F (t u p : ℝ) := (u * B.Q t - p * B.V t) / B.k
def G (t u p : ℝ) := (p * B.u t - u * B.p t) / B.k
def go (t u p : ℝ) : Sol (fun s => B.a (t+s)) (fun s => 3*B.r (t+s)^2) B.E where
  y s := B.F t u p * B.u (t+s) + B.G t u p * B.V (t+s)
  p s := B.F t u p * B.p (t+s) + B.G t u p * B.Q (t+s)
  dy s := by
    have d := (hasDerivAt_id' s).const_add t
    apply ((((B.du _).comp s d).const_mul (B.F t u p)).fun_add
      (((B.dV _).comp s d).const_mul (B.G t u p))).congr_deriv
    ring
  dp s := by
    have d := (hasDerivAt_id' s).const_add t
    apply ((((B.dp _).comp s d).const_mul (B.F t u p)).fun_add
      (((B.dQ _).comp s d).const_mul (B.G t u p))).congr_deriv
    ring

lemma gy (t u p : ℝ) : (B.go t u p).y 0 = u := by
  simp only [go,F,G,add_zero]
  have := B.pk
  field_simp
  linear_combination u * B.det t
lemma gp (t u p : ℝ) : (B.go t u p).p 0 = p := by
  simp only [go,F,G,add_zero]
  have := B.pk
  field_simp
  linear_combination p * B.det t

lemma full (t : ℝ) : B.w (t+2*π) = B.w t + 2*π := by
  rw [two_mul,← add_assoc,B.turn,B.turn,add_assoc]

lemma last (t u p : ℝ) (hu : 0 ≤ u) : (B.go t u p).y (2*π) ≤ 0 := by
  have hh := B.gy t u p
  simp only [go,add_zero,Path.u,V] at hh ⊢
  rw [B.full,show (B.w t + 2*π)/2 = B.w t/2 + π by ring,cos_add_pi,sin_add_pi]
  have h : 0 ≤ B.F t u p * cos (B.w t/2) + B.G t u p * sin (B.w t/2) := by
    apply nonneg_of_mul_nonneg_right _ (sqrt_pos.mpr (B.pos t))
    linarith only [hh,hu]
  linarith only [mul_nonneg (sqrt_nonneg (B.r (t+2*π))) h]

lemma green (t s : ℝ) (hs : s ∈ Ioo 0 (2*π)) : 0 < (B.go t 0 1).y s := by
  have h : 0 < sin (B.w (t+s)/2 - B.w t/2) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith [B.mono (show t < t+s from lt_add_of_pos_right _ hs.1)]
    · have h := B.mono (add_lt_add_right hs.2 t)
      rw [B.full] at h
      linarith
  rw [sin_sub] at h
  have := B.pk
  simp only [go,F,G,zero_mul,one_mul,zero_sub,sub_zero,Path.u,V]
  field_simp
  nlinarith only [mul_pos (mul_pos (sqrt_pos.mpr (B.pos t))
    (sqrt_pos.mpr (B.pos (t+s)))) h,h]

end Ref

private lemma posSq (x : ℝ) : HasDerivAt (fun z : ℝ => max z 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · rw [max_eq_right h.le,mul_zero]
    apply (hasDerivAt_const x ((0:ℝ)^2)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    exact congrArg (fun a : ℝ => a^2) (max_eq_right (le_of_lt hz))
  · subst x
    simp only [max_self,mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => max t 0) from continuous_id.max continuous_const).continuousWithinAt
        (x := 0) (s := {0}ᶜ) |>.tendsto
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    simp only [zero_add,max_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
      sub_zero,smul_eq_mul]
    rcases le_total t 0 with h|h
    · simp [max_eq_right h]
    · rw [max_eq_left h]; field_simp
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun z : ℝ => z^2) (2*x) x := by
      simpa using (hasDerivAt_id' x).fun_pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    exact congrArg (fun a : ℝ => a^2) (max_eq_left (le_of_lt hz))

private lemma under {f g : ℝ → ℝ → ℝ} (a b x : ℝ)
    (cf : ∀ t, Continuous (f t)) (cg : Continuous (fun y : ℝ × ℝ => g y.1 y.2))
    (hd : ∀ t s, HasDerivAt (fun u => f u s) (g t s) t) :
    HasDerivAt (fun t => ∫ s in a..b, f t s) (∫ s in a..b, g x s) x := by
  let D := Icc (x-1) (x+1)
  have hm : D ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C,hC⟩ := (show IsCompact (D ×ˢ uIcc a b) from isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn cg.continuousOn
  have cx : Continuous (g x) := cg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g) (bound := fun _ => C)
    hm (Eventually.of_forall fun u => (cf u).aestronglyMeasurable)
    ((cf x).intervalIntegrable _ _) cx.aestronglyMeasurable
    (Eventually.of_forall fun t ht u hu => hC (u,t) ⟨hu,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun s _ t _ => hd t s)).2

namespace Path
variable {c : ℝ} (A : Path c) (B : Ref)
def Y (t : ℝ) := B.go t (A.u t) (A.p t)
def Z (t : ℝ) := B.go t (A.p t) (B.E * A.u t)
def W (t : ℝ) := B.go t 0 1
def gap (t : ℝ) := A.a t - B.a t
def kick (t : ℝ) := 3*A.r t*B.r t*A.u t
def m (t s : ℝ) := B.a (t+s) * (max ((A.Y B t).y s) 0)^2
def j (t s : ℝ) := 2 * B.a (t+s) * max ((A.Y B t).y s) 0
def da (t : ℝ) := - (2*A.v t) / (2*A.r t)^2
lemma d_a (t : ℝ) : HasDerivAt A.a (A.da t) t := by
  have h := A.pos t
  apply ((hasDerivAt_const t (1:ℝ)).fun_div ((A.dr t).const_mul 2)
    (show 2*A.r t ≠ 0 by positivity)).congr_deriv
  simp only [da,zero_mul,one_mul,zero_sub]
lemma cda : Continuous A.da := by
  have hv := cont A.dv
  have hr := cont A.dr
  unfold da
  exact (continuous_const.mul hv).neg.div ((continuous_const.mul hr).pow _)
    (fun t => by have := A.pos t; positivity)

private lemma force (t : ℝ) (he : A.E = B.E) :
    A.a t * (A.E - 3*A.r t^2) * A.u t - B.a t * (B.E - 3*B.r t^2) * A.u t =
    A.gap B t * (B.E * A.u t + A.kick B t) := by
  have := A.pos t
  have := B.pos t
  unfold gap kick a
  rw [he]
  field_simp
  ring

lemma dF (he : A.E = B.E) (t : ℝ) :
    HasDerivAt (fun x => B.F x (A.u x) (A.p x))
      (A.gap B t * (B.F t (A.p t) (B.E * A.u t) + A.kick B t * B.F t 0 1)) t := by
  apply ((((A.du t).fun_mul (B.dQ t)).fun_sub ((A.dp t).fun_mul (B.dV t))).div_const B.k).congr_deriv
  unfold Ref.F
  have h := A.force B t he
  unfold gap at *
  linear_combination -(B.V t / B.k) * h

lemma dG (he : A.E = B.E) (t : ℝ) :
    HasDerivAt (fun x => B.G x (A.u x) (A.p x))
      (A.gap B t * (B.G t (A.p t) (B.E * A.u t) + A.kick B t * B.G t 0 1)) t := by
  apply ((((A.dp t).fun_mul (B.du t)).fun_sub ((A.du t).fun_mul (B.dp t))).div_const B.k).congr_deriv
  unfold Ref.G
  have h := A.force B t he
  unfold gap at *
  linear_combination (B.u t / B.k) * h

lemma dY (he : A.E = B.E) (t s : ℝ) :
    HasDerivAt (fun x => (A.Y B x).y s)
      (B.a (t+s) * (A.Y B t).p s +
        A.gap B t * ((A.Z B t).y s + A.kick B t * (W B t).y s)) t := by
  have d := (hasDerivAt_id' t).add_const s
  apply (((A.dF B he t).fun_mul ((B.du _).comp t d)).fun_add
    ((A.dG B he t).fun_mul ((B.dV _).comp t d))).congr_deriv
  simp only [Y,Z,W,Ref.go,comp_apply]
  ring

def ms (t s : ℝ) := B.da (t+s) * (max ((A.Y B t).y s) 0)^2 +
    A.j B t s * (B.a (t+s) * (A.Y B t).p s)
def mt (t s : ℝ) := A.ms B t s + A.gap B t * (A.j B t s * (A.Z B t).y s +
    A.kick B t * (A.j B t s * (W B t).y s))

lemma dms (t s : ℝ) : HasDerivAt (A.m B t) (A.ms B t s) s := by
  have d := (hasDerivAt_id' s).const_add t
  apply (((B.d_a _).comp s d).fun_mul ((posSq _).comp s ((A.Y B t).dy s))).congr_deriv
  simp only [ms,j,comp_apply]
  ring

lemma dmt (he : A.E = B.E) (t s : ℝ) :
    HasDerivAt (fun x => A.m B x s) (A.mt B t s) t := by
  have d := (hasDerivAt_id' t).add_const s
  apply (((B.d_a _).comp t d).fun_mul ((posSq _).comp t (A.dY B he t s))).congr_deriv
  simp only [mt,ms,j,comp_apply]
  ring

lemma cmt : Continuous (fun y : ℝ × ℝ => A.mt B y.1 y.2) := by
  have hu := A.cu
  have hp := A.cp
  have hr := cont A.dr
  have hr' := cont B.dr
  have ha := A.ca
  have ha' := B.ca
  have hd := B.cda
  have hu' := B.cu
  have hp' := B.cp
  have hv := B.cV
  have hq := B.cQ
  unfold mt ms j Y Z W gap kick
  simp only [Ref.go, Ref.F, Ref.G]
  fun_prop

def total (t : ℝ) := (∫ s in (0:ℝ)..t, A.a s * A.u s^2) + ∫ s in (0:ℝ)..2*π, A.m B t s
lemma dtot (he : A.E = B.E) (t : ℝ) : HasDerivAt (A.total B)
    (A.a t * A.u t^2 + ∫ s in (0:ℝ)..2*π, A.mt B t s) t :=
  (prim (A.ca.mul (A.cu.pow 2)) 0 t).fun_add
    (under _ _ _ (fun x => cont (A.dms B x)) (A.cmt B) (A.dmt B he))

lemma cj (t : ℝ) : Continuous (A.j B t) :=
  (continuous_const.mul (B.ca.comp (continuous_const.add continuous_id))).mul
    ((A.Y B t).cy.max continuous_const)

lemma cdms (t : ℝ) : Continuous (A.ms B t) :=
  ((B.cda.comp (continuous_const.add continuous_id)).mul
    (((A.Y B t).cy.max continuous_const).pow 2)).add
    ((A.cj B t).mul ((B.ca.comp (continuous_const.add continuous_id)).mul (A.Y B t).cp))

lemma dt (he : A.E = B.E) (t : ℝ) (hu : 0 < A.u t) :
    HasDerivAt (A.total B) (A.gap B t * ((A.u t ^ 2 +
      ∫ s in (0:ℝ)..2*π, A.j B t s * (A.Z B t).y s) +
      A.kick B t * ∫ s in (0:ℝ)..2*π, A.j B t s * (W B t).y s)) t := by
  apply (A.dtot B he t).congr_deriv
  have h₁ : Continuous (fun s => A.j B t s * (A.Z B t).y s) := (A.cj B t).mul (A.Z B t).cy
  have h₂ : Continuous (fun s => A.kick B t * (A.j B t s * (W B t).y s)) := continuous_const (y := A.kick B t) |>.mul ((A.cj B t).mul (W B t).cy)
  have h₃ : Continuous (fun s => A.gap B t * (A.j B t s * (A.Z B t).y s +
      A.kick B t * (A.j B t s * (W B t).y s))) := continuous_const.mul (h₁.add h₂)
  unfold mt
  rw [integral_add ((A.cdms B t).intervalIntegrable _ _)
    (h₃.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,integral_eq_sub_of_hasDerivAt (fun s _ => A.dms B t s)
      ((A.cdms B t).intervalIntegrable _ _)]
  simp only [m, Y, max_eq_right (B.last t _ (A.p t) hu.le),B.gy,max_eq_left hu.le, add_zero,gap]
  ring

lemma up {t : ℝ} (h : 0 ≤ t) (hw : A.w t < π) : 0 < A.u t := by
  have h' := A.mono.monotone h
  rw [A.start] at h'
  exact mul_pos (sqrt_pos.mpr (A.pos _)) (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩)

lemma ene : 0 ≤ A.E := by unfold E; positivity

lemma positive (he : A.E = B.E) {t : ℝ} (ht : 0 < t) (hw : A.w t < π) :
    ∃ d, HasDerivAt (A.total B) (A.gap B t * d) t ∧ 0 < d := by
  have hu := A.up ht.le hw
  refine ⟨_, A.dt B he t hu, ?_⟩
  have hb : A.p t ≤ √B.E * A.u t := by
    let S : Sol A.a (fun x => 3*A.r x^2) A.E := ⟨A.u,A.p,A.du,A.dp⟩
    rw [← he]
    apply S.slope ht.le A.ca A.pa (fun _ => by positivity) A.ene
    · exact fun s hs => (A.up hs.1 ((A.mono.monotone hs.2).trans_lt hw)).le
    change A.p 0 ≤ √A.E * A.u 0
    rw [A.p0,A.u0,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
    exact le_sqrt_of_sq_le (by unfold E; nlinarith [sq_nonneg (A.r 0),sq_nonneg (A.z 0)])
  have hk := (A.Y B t).kernel (A.Z B t) (W B t) (two_pi_pos)
    (B.ca.comp (continuous_const.add continuous_id)) (fun s => B.pa _)
    (fun _ => by positivity) B.ene
    (by rw [Y,B.gy]; exact hu) (by rw [Z,Y,B.gy,B.gp]) (by rw [Z,Y,B.gp,B.gy])
    (B.gy _ _ _) (B.gp _ _ _) (by rw [Y,B.gy,B.gp]; exact hb)
    (B.green t) (B.last _ _ _ hu.le)
  rw [show (A.Y B t).y 0 = A.u t from B.gy _ _ _] at hk
  refine add_pos_of_nonneg_of_pos hk (mul_pos ?_ ?_)
  · unfold kick
    exact mul_pos (mul_pos (mul_pos (by norm_num) (A.pos _)) (B.pos _)) hu
  apply integral_pos two_pi_pos ((A.cj B t).mul (W B t).cy).continuousOn
  · intro s hs
    have hv : 0 ≤ (W B t).y s := by
      rcases hs.2.eq_or_lt with h|h
      · subst s
        apply ge_of_tendsto ((W B t).cy.continuousWithinAt
          (x := 2*π) (s := Iio (2*π)))
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (lt_mem_nhds two_pi_pos)] with x hx hx'
        exact (B.green t x ⟨hx',hx⟩).le
      exact (B.green t s ⟨hs.1,h⟩).le
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (B.pa _).le) (le_max_right _ _)) hv
  have h0 : 0 < (A.Y B t).y 0 := by rw [Y,B.gy]; exact hu
  have hN := ((A.Y B t).cy.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hI : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s ∧ s < 2*π := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds two_pi_pos)]
      with s h1 h2 using ⟨h1,h2⟩
  obtain ⟨s,hs,hs',hs''⟩ := (hN.and hI).exists
  exact ⟨s,⟨le_of_lt hs',le_of_lt hs''⟩,mul_pos
    (mul_pos (mul_pos (by norm_num) (B.pa _)) (lt_max_of_lt_left hs)) (B.green t s ⟨hs',hs''⟩)⟩
end Path

namespace Path
variable {c : ℝ} (A : Path c)
def proj (t s : ℝ) := (A.r s * cos (t-s) + A.v s * sin (t-s))^2 +
    (A.z s * sin (t-s))^2

lemma projD (t s : ℝ) : HasDerivAt (A.proj t)
    (-2*c * sin (A.w s) * A.z s / A.r s * sin (t-s)^2) s := by
  have d := (hasDerivAt_id' s).const_sub t
  apply (((((A.dr s).fun_mul d.cos).fun_add ((A.dv s).fun_mul d.sin)).fun_pow 2).fun_add
    (((A.dz s).fun_mul d.sin).fun_pow 2)).congr_deriv
  have := A.pos s
  norm_num
  field_simp
  ring

def rad (r v z t : ℝ) := (r*cos t + v*sin t)^2 + (z*sin t)^2

lemma radial (hc : c ≠ 0) {t : ℝ} (ht : 0 < t) (hw : A.w t < π) :
    0 < c * (rad (A.r 0) (A.v 0) (A.z 0) t - A.r t ^ 2) := by
  let f := fun s => -c * A.proj t s
  let d := fun s => 2*c^2 * sin (A.w s) * A.z s / A.r s * sin (t-s)^2
  have hd (s) : HasDerivAt f (d s) s := by
    apply ((A.projD t s).const_mul (-c)).congr_deriv
    unfold d
    ring
  let b := max 0 (t-π/2)
  have hb : b < t := max_lt ht (by linarith [pi_pos])
  have hb' : 0 ≤ b := le_max_left _ _
  have hi : f 0 ≤ f b := by
    apply inc hb'
    intro s hs
    have h : A.w s ∈ Icc 0 π :=
      ⟨A.start ▸ A.mono.monotone hs.1,(A.mono (hs.2.trans_lt hb)).le.trans hw.le⟩
    exact ⟨_,hd s,mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (sin_nonneg_of_mem_Icc h)) (A.spin s).le) (A.pos s).le) (sq_nonneg _)⟩
  have hj : f b < f t := by
    apply rise hb (cont hd)
    intro s hs
    have h := A.mono (hb'.trans_lt hs.1)
    rw [A.start] at h
    have h' := sin_pos_of_pos_of_lt_pi h ((A.mono hs.2).trans hw)
    have h'' := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hs.2)
      (by linarith [lt_of_le_of_lt (le_max_right 0 (t-π/2)) hs.1,pi_pos])
    refine ⟨_,hd s,?_⟩
    unfold d
    have := A.spin s
    have := A.pos s
    positivity
  have h := hi.trans_lt hj
  simp [f,proj] at h
  unfold rad
  linarith only [h]

structure Match (B : Ref) : Prop where
  r : B.r 0 = A.r 0
  v : B.v 0 = A.v 0
  z : B.z 0 = A.z 0
  sq : ∀ t, B.r t ^ 2 = rad (A.r 0) (A.v 0) (A.z 0) t

variable {A} {B : Ref}
lemma Match.eqE (h : A.Match B) : A.E = B.E := by simp [E,h.r,h.v,h.z]
lemma Match.gpos (h : A.Match B) (hc : c ≠ 0) {t : ℝ} (ht : 0 < t) (hw : A.w t < π) :
    0 < c * A.gap B t := by
  have H := A.radial hc ht hw
  rw [← h.sq] at H
  have hp := A.pos t
  have hq := B.pos t
  have he : c * A.gap B t = c * (B.r t ^ 2 - A.r t ^ 2) /
      (2*A.r t*B.r t*(B.r t+A.r t)) := by
    unfold gap a
    field_simp
    ring
  rw [he]
  exact div_pos H (by positivity)

lemma Match.initial (h : A.Match B) :
    A.total B 0 = ∫ s in (0:ℝ)..π, (1 + cos (B.w s)) / 4 := by
  have hu : A.u 0 = B.u 0 := by rw [A.u0,B.u0,h.r]
  have hp : A.p 0 = B.p 0 := by rw [A.p0,B.p0,h.r,h.v]
  have hf : B.F 0 (A.u 0) (A.p 0) = 1 := by
    rw [Ref.F,hu,hp,B.det,div_self B.pk.ne']
  have hg : B.G 0 (A.u 0) (A.p 0) = 0 := by
    rw [Ref.G,hu,hp,mul_comm,sub_self,zero_div]
  have hm (s) : A.m B 0 s = B.a s * max (B.u s) 0 ^ 2 := by
    simp [m,Y,Ref.go,hf,hg]
  have hw : B.w π = π := by simpa [B.start] using B.turn 0
  have cf := cont (A.dms B 0)
  unfold total
  rw [integral_same,zero_add,← integral_add_adjacent_intervals
    (cf.intervalIntegrable 0 π) (cf.intervalIntegrable π (2*π))]
  have hz : (∫ s in π..2*π, A.m B 0 s) = 0 := by
    rw [← integral_zero (a := π) (b := 2*π)]
    apply integral_congr
    rw [uIcc_of_le (by linarith [pi_pos] : π ≤ 2*π)]
    intro s hs
    have hl := B.mono.monotone hs.1
    have hr := B.mono.monotone hs.2
    rw [hw] at hl
    have hh : B.w (2*π) = 2*π := by simpa [B.start] using B.full 0
    rw [hh] at hr
    have hn : B.u s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _)
      (cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [pi_pos]))
    simp [hm,max_eq_right hn]
  rw [hz,add_zero]
  apply integral_congr
  rw [uIcc_of_le pi_pos.le]
  intro s hs
  have hu' : 0 ≤ B.u s := by
    rcases hs.2.eq_or_lt with hh|hh
    · subst s; simp [u,hw]
    exact (B.up hs.1 ((B.mono hh).trans_eq hw)).le
  rw [hm,max_eq_left hu',B.mass]

lemma finish (A : Path c) (B : Ref) (t : ℝ) (ht : A.w t = π) :
    A.total B t = ∫ s in (0:ℝ)..t, (1 + cos (A.w s)) / 4 := by
  have hu : A.u t = 0 := by simp [u,ht]
  have hp : A.p t ≤ 0 := by
    simp only [p,ht,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (sqrt_nonneg _) (neg_nonpos.mpr (A.spin _).le)
  have hz : (∫ s in (0:ℝ)..2*π, A.m B t s) = 0 := by
    trans ∫ _s in (0:ℝ)..2*π, (0:ℝ)
    swap
    · exact integral_zero
    apply integral_congr
    rw [uIcc_of_le two_pi_pos.le]
    intro s hs
    have hn : (A.Y B t).y s ≤ 0 := by
      rcases hs.1.eq_or_lt with h|h
      · subst s; rw [Y,B.gy,hu]
      rcases hs.2.eq_or_lt with h'|h'
      · subst s; exact B.last _ _ _ hu.ge
      have he : (A.Y B t).y s = A.p t * (B.go t 0 1).y s := by
        simp only [Y,Ref.go,Ref.F,Ref.G,hu]
        ring
      rw [he]
      exact mul_nonpos_of_nonpos_of_nonneg hp (B.green t s ⟨h,h'⟩).le
    simp [m,max_eq_right hn]
  unfold total
  rw [hz,add_zero]
  exact integral_congr fun s _ => A.mass s

lemma Match.half (h : A.Match B) (hc : c ≠ 0) {t : ℝ} (ht : A.w t = π) :
    c * (∫ s in (0:ℝ)..π, (1 + cos (B.w s)) / 4) <
    c * (∫ s in (0:ℝ)..t, (1 + cos (A.w s)) / 4) := by
  rw [← h.initial,← A.finish B t ht]
  have hp : 0 < t := A.mono.lt_iff_lt.mp (by rw [A.start,ht]; exact pi_pos)
  apply rise hp (continuous_const.mul (cont (A.dtot B h.eqE)))
  intro s hs
  have hw := (A.mono hs.2).trans_eq ht
  obtain ⟨d,hd,hd'⟩ := A.positive B h.eqE hs.1 hw
  exact ⟨_,hd.const_mul c,by rw [← mul_assoc]; exact mul_pos (h.gpos hc hs.1 hw) hd'⟩
end Path

structure Cart (c : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (i t) t
  dy : ∀ t, HasDerivAt y (j t) t
  di : ∀ t, HasDerivAt i (-x t + c*y t^2 / √(x t^2+y t^2)^3) t
  dj : ∀ t, HasDerivAt j (-y t - c*(x t*y t) / √(x t^2+y t^2)^3) t
  init : 0 < x 0
  init' : y 0 = 0
  det : ∀ t, 0 < x t * j t - y t * i t

namespace Cart
variable {c : ℝ} (D : Cart c)
def r (t : ℝ) := √(D.x t^2 + D.y t^2)
def v (t : ℝ) := (D.x t * D.i t + D.y t * D.j t) / D.r t
def z (t : ℝ) := (D.x t * D.j t - D.y t * D.i t) / D.r t
lemma sq (t : ℝ) : D.r t^2 = D.x t^2 + D.y t^2 := sq_sqrt (by positivity)
lemma pos (t : ℝ) : 0 < D.r t := by
  apply sqrt_pos.mpr
  by_contra! hn
  have hx : D.x t = 0 := by nlinarith [sq_nonneg (D.y t)]
  have hy : D.y t = 0 := by nlinarith [sq_nonneg (D.x t)]
  have h := D.det t
  simp [hx,hy] at h
lemma spin (t : ℝ) : 0 < D.z t := div_pos (D.det _) (D.pos _)
lemma dr (t : ℝ) : HasDerivAt D.r (D.v t) t := by
  have h := D.pos t
  have hh := D.sq t
  apply ((((D.dx t).fun_pow 2).fun_add ((D.dy t).fun_pow 2)).sqrt
    (by rw [← hh]; positivity)).congr_deriv
  norm_num [v,r]
  ring
lemma dv (t : ℝ) : HasDerivAt D.v ((D.z t ^ 2 - D.r t ^ 2) / D.r t) t := by
  have h := D.pos t
  apply ((((D.dx t).fun_mul (D.di t)).fun_add ((D.dy t).fun_mul (D.dj t))).fun_div
    (D.dr t) h.ne').congr_deriv
  change ((D.i t * D.i t + D.x t * (-D.x t + c*D.y t^2/D.r t^3) +
    (D.j t * D.j t + D.y t * (-D.y t - c*(D.x t*D.y t)/D.r t^3))) * D.r t -
    (D.x t*D.i t+D.y t*D.j t)*D.v t) / D.r t^2 = _
  have hv : D.i t^2 + D.j t^2 = D.v t^2 + D.z t^2 := by
    unfold v z
    field_simp
    linear_combination (D.i t^2 + D.j t^2) * D.sq t
  have hh : D.x t*D.i t+D.y t*D.j t = D.v t * D.r t :=
    (div_mul_cancel₀ _ h.ne').symm
  rw [hh]
  have ha : D.i t * D.i t + D.x t * (-D.x t + c*D.y t^2/D.r t^3) +
    (D.j t * D.j t + D.y t * (-D.y t - c*(D.x t*D.y t)/D.r t^3)) =
    D.v t^2 + D.z t^2 - D.r t^2 := by
    rw [← hv,D.sq]
    ring
  rw [ha]
  field_simp
  ring

lemma dz (t : ℝ) : HasDerivAt D.z ((-c * (D.y t / D.r t) - D.v t * D.z t) / D.r t) t := by
  have h := D.pos t
  apply ((((D.dx t).fun_mul (D.dj t)).fun_sub ((D.dy t).fun_mul (D.di t))).fun_div
    (D.dr t) h.ne').congr_deriv
  have ha : D.i t * D.j t + D.x t * (-D.y t - c*(D.x t*D.y t)/D.r t^3) -
    (D.j t * D.i t + D.y t * (-D.x t + c*D.y t^2/D.r t^3)) = -c * (D.y t/D.r t) := by
    field_simp
    linear_combination c * D.y t * D.sq t
  change (_ - _)/D.r t^2 = _
  erw [ha]
  unfold z
  field_simp

lemma r0 : D.r 0 = D.x 0 := by simp [r,D.init',sqrt_sq D.init.le]
lemma v0 : D.v 0 = D.i 0 := by
  simp [v,D.r0,D.init',D.init.ne']
lemma z0 : D.z 0 = D.j 0 := by
  simp [z,D.r0,D.init',D.init.ne']

def path (w : ℝ → ℝ) (h : w 0 = 0) (hw : ∀ t, HasDerivAt w (D.z t / D.r t) t)
    (hy : ∀ t, sin (w t) = D.y t / D.r t) : Path c where
  r := D.r
  v := D.v
  z := D.z
  w := w
  pos := D.pos
  dr := D.dr
  dv := D.dv
  dz t := by rw [hy]; exact D.dz t
  dw := hw
  start := h
  spin := D.spin

lemma angle {w : ℝ → ℝ} (hd : ∀ t, HasDerivAt w (deriv w t) t)
    (hx : ∀ t, D.x t = D.r t * cos (w t)) (hy : ∀ t, D.y t = D.r t * sin (w t)) (t : ℝ) :
    HasDerivAt w (D.z t / D.r t) t := by
  have hi := (D.dr t).fun_mul (hd t).cos
  have hj := (D.dr t).fun_mul (hd t).sin
  rw [← funext hx] at hi
  rw [← funext hy] at hj
  apply (hd t).congr_deriv
  unfold z
  rw [(D.dx t).unique hi, (D.dy t).unique hj, hx,hy]
  have := D.pos t
  field_simp
  linear_combination -deriv w t * D.r t * sin_sq_add_cos_sq (w t)

def arg (t : ℝ) := ∫ s in (0:ℝ)..t, D.z s / D.r s
lemma arg0 : D.arg 0 = 0 := integral_same
lemma darg (t : ℝ) : HasDerivAt D.arg (D.z t / D.r t) t :=
  prim ((cont D.dz).div (cont D.dr) (fun s => (D.pos s).ne')) _ _

lemma rot (t : ℝ) : cos (D.arg t) = D.x t / D.r t ∧ sin (D.arg t) = D.y t / D.r t := by
  let f := fun s => D.x s / D.r s
  let g := fun s => D.y s / D.r s
  have df (s) : HasDerivAt f (-g s * (D.z s/D.r s)) s := by
    have h := D.pos s
    apply ((D.dx s).fun_div (D.dr s) h.ne').congr_deriv
    unfold g v z
    field_simp
    linear_combination D.i s * D.sq s
  have dg (s) : HasDerivAt g (f s * (D.z s/D.r s)) s := by
    have h := D.pos s
    apply ((D.dy s).fun_div (D.dr s) h.ne').congr_deriv
    unfold f v z
    field_simp
    linear_combination D.j s * D.sq s
  let b := fun s => (cos (D.arg s) - f s)^2 + (sin (D.arg s) - g s)^2
  have db (s) : HasDerivAt b 0 s := by
    apply (((((D.darg s).cos).fun_sub (df s)).fun_pow 2).fun_add
      ((((D.darg s).sin).fun_sub (dg s)).fun_pow 2)).congr_deriv
    norm_num
    ring
  have h := cst db t 0
  have h0 : b 0 = 0 := by simp [b,f,g,D.arg0,D.r0,D.init',D.init.ne']
  rw [h0] at h
  change (cos (D.arg t) - f t)^2 + (sin (D.arg t) - g t)^2 = 0 at h
  change cos (D.arg t) = f t ∧ sin (D.arg t) = g t
  constructor
  · nlinarith [sq_nonneg (sin (D.arg t) - g t)]
  · nlinarith [sq_nonneg (cos (D.arg t) - f t)]
end Cart

def X (r v t : ℝ) := r*cos t + v*sin t
def C (r v z t : ℝ) := X r v t / √(Path.rad r v z t)

private lemma makeRef {c : ℝ} (A : Path c) :
    ∃ B : Ref, A.Match B ∧ ∀ t, cos (B.w t) = C (A.r 0) (A.v 0) (A.z 0) t := by
  let r := A.r 0
  let v := A.v 0
  let z := A.z 0
  have hr : 0 < r := A.pos _
  have hz : 0 < z := A.spin _
  let D : Cart 0 := {
    x := X r v
    y := fun t => z*sin t
    i := fun t => r*(-sin t) + v*cos t
    j := fun t => z*cos t
    dx := fun t => ((hasDerivAt_cos t).const_mul r).fun_add ((hasDerivAt_sin t).const_mul v)
    dy := fun t => (hasDerivAt_sin t).const_mul z
    di := fun t => by
      apply ((((hasDerivAt_sin t).neg).const_mul r).fun_add
        ((hasDerivAt_cos t).const_mul v)).congr_deriv
      unfold X
      ring
    dj := fun t => by apply ((hasDerivAt_cos t).const_mul z).congr_deriv; ring
    init := by simpa [X] using hr
    init' := by simp
    det := fun t => by
      unfold X
      apply lt_of_lt_of_eq (mul_pos hr hz)
      symm
      linear_combination r*z * sin_sq_add_cos_sq t }
  let L := D.path D.arg D.arg0 D.darg (fun t => (D.rot t).2)
  have xr (t) : D.r t ^ 2 = Path.rad r v z t := D.sq t
  have pr (t) : D.r (t+π) = D.r t := by
    have h : D.r (t+π)^2 = D.r t^2 := by
      rw [xr,xr]
      simp [Path.rad,sin_add_pi,cos_add_pi]
      ring
    nlinarith [D.pos (t+π),D.pos t]
  have dz (t) : D.z t = r*z / D.r t := by
    unfold Cart.z
    congr 1
    change X r v t * (z*cos t) - z*sin t*(r*(-sin t) + v*cos t) = _
    unfold X
    linear_combination r*z * sin_sq_add_cos_sq t
  have mo : StrictMono D.arg := L.mono
  have hmid (t) (ht : t ∈ Ioo 0 π) : 0 < sin (D.arg t) := by
    rw [(D.rot t).2]
    exact div_pos (mul_pos hz (sin_pos_of_mem_Ioo ht)) (D.pos _)
  have hpi : D.arg π = π := by
    have p := mo pi_pos
    rw [D.arg0] at p
    have hs : sin (D.arg π) = 0 := by
      rw [(D.rot π).2]
      change z*sin π / _ = 0
      simp
    rcases lt_trichotomy (D.arg π) π with h|h|h
    · exact ((sin_pos_of_pos_of_lt_pi p h).ne hs.symm).elim
    · exact h
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc pi_pos.le (cont D.darg).continuousOn
      (show π ∈ Icc (D.arg 0) (D.arg π) by rw [D.arg0]; exact ⟨pi_pos.le,h.le⟩)
    have h' := hmid t ⟨mo.lt_iff_lt.mp (by rw [ht,D.arg0]; exact pi_pos),
      mo.lt_iff_lt.mp (by rw [ht]; exact h)⟩
    rw [ht,sin_pi] at h'
    exact (lt_irrefl _ h').elim
  have turn (t) : D.arg (t+π) = D.arg t + π := by
    have h (s) : HasDerivAt (fun u => D.arg (u+π) - D.arg u) 0 s := by
      apply (((D.darg _).comp s ((hasDerivAt_id' s).add_const π)).sub (D.darg s)).congr_deriv
      simp [dz,pr]
    have h' := cst h t 0
    rw [zero_add,hpi,D.arg0] at h'
    linarith
  refine ⟨⟨L,turn⟩,⟨?_,?_,?_,xr⟩,fun t => (D.rot t).1⟩
  · change D.r 0 = r
    rw [D.r0]
    change X r v 0 = r
    simp [X]
  · change D.v 0 = v
    rw [D.v0]
    change r * -sin 0 + v*cos 0 = v
    simp
  · change D.z 0 = z
    rw [D.z0]
    change z*cos 0 = z
    simp

structure Orbit (c P : ℝ) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  i : ℝ → ℝ
  j : ℝ → ℝ
  w : ℝ → ℝ
  dx : ∀ t, HasDerivAt x (i t) t
  dy : ∀ t, HasDerivAt y (j t) t
  di : ∀ t, HasDerivAt i (-x t + c*y t^2 / √(x t^2+y t^2)^3) t
  dj : ∀ t, HasDerivAt j (-y t - c*(x t*y t) / √(x t^2+y t^2)^3) t
  pos : ∀ t, 0 < x t^2+y t^2
  pol : ∀ t, x t = √(x t^2+y t^2)*cos (w t) ∧ y t = √(x t^2+y t^2)*sin (w t)
  dw : ∀ t, HasDerivAt w (deriv w t) t
  spin : ∀ t, 0 < deriv w t
  turn : ∀ t, w (t+P) = w t + 2*π

namespace Orbit
variable {c P : ℝ} (O : Orbit c P)
def r (t : ℝ) := √(O.x t^2 + O.y t^2)
lemma pr (t : ℝ) : 0 < O.r t := sqrt_pos.mpr (O.pos t)
lemma cr : Continuous O.r := ((cont O.dx |>.pow 2).add ((cont O.dy).pow 2)).sqrt
lemma mono : StrictMono O.w := strictMono_of_deriv_pos O.spin
lemma det (t : ℝ) : 0 < O.x t*O.j t - O.y t*O.i t := by
  have d : HasDerivAt O.r _ t :=
    (((O.dx t).fun_pow 2).fun_add ((O.dy t).fun_pow 2)).sqrt (O.pos t).ne'
  have d' := d.differentiableAt.hasDerivAt
  have di := d'.fun_mul (O.dw t).cos
  have dj := d'.fun_mul (O.dw t).sin
  have hx (s) : O.x s = O.r s*cos (O.w s) := (O.pol s).1
  have hy (s) : O.y s = O.r s*sin (O.w s) := (O.pol s).2
  rw [← funext hx] at di
  rw [← funext hy] at dj
  rw [(O.dx t).unique di,(O.dy t).unique dj,hx,hy]
  apply lt_of_lt_of_eq (mul_pos (sq_pos_of_pos (O.pr t)) (O.spin t))
  symm
  linear_combination O.r t ^ 2 * deriv O.w t * sin_sq_add_cos_sq (O.w t)

def flip : Orbit (-c) P where
  x t := -O.x t
  y t := -O.y t
  i t := -O.i t
  j t := -O.j t
  w t := O.w t + π
  dx t := (O.dx t).neg
  dy t := (O.dy t).neg
  di t := by
    apply (O.di t).neg.congr_deriv
    simp only [neg_sq]
    ring
  dj t := by
    apply (O.dj t).neg.congr_deriv
    simp only [neg_sq]
    ring
  pos t := by simpa only [neg_sq] using O.pos t
  pol t := by
    simp only [neg_sq,cos_add_pi,sin_add_pi,mul_neg,neg_inj]
    exact O.pol t
  dw t := ((O.dw t).add_const π).differentiableAt.hasDerivAt
  spin t := by rw [((O.dw t).add_const π).deriv]; exact O.spin t
  turn t := by rw [O.turn]; ring

def out (b σ : ℝ) (hs : σ = 1 ∨ σ = -1) (hb : cos (O.w b) = 1) (hb' : sin (O.w b) = 0) :
    Cart c where
  x t := O.x (b+σ*t)
  y t := σ*O.y (b+σ*t)
  i t := σ*O.i (b+σ*t)
  j t := O.j (b+σ*t)
  dx t := by
    apply ((O.dx _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).congr_deriv
    ring
  dy t := by
    apply (((O.dy _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).const_mul σ).congr_deriv
    rcases hs with rfl|rfl <;> ring
  di t := by
    apply (((O.di _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).const_mul σ).congr_deriv
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_sq] <;> ring
  dj t := by
    apply ((O.dj _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).congr_deriv
    rcases hs with rfl|rfl <;> simp only [one_mul,neg_one_mul,neg_sq] <;> ring
  init := by simpa [hb] using (show 0 < O.x b from by rw [(O.pol b).1,hb,mul_one]; exact O.pr _)
  init' := by simp only [mul_zero,add_zero]; rw [(O.pol b).2,hb']; ring
  det t := by
    have h := O.det (b+σ*t)
    rcases hs with rfl|rfl <;> simpa using h

lemma half (hc : c ≠ 0) (b σ h : ℝ) (hs : σ = 1 ∨ σ = -1)
    (n : ℤ) (hb : O.w b = n*(2*π)) (hh : O.w (b+σ*h) = O.w b + σ*π) :
    c * (∫ s in (0:ℝ)..π, (1 + C (O.x b) (σ*O.i b) (O.j b) s) / 4) <
    c * (∫ s in (0:ℝ)..h, (1 + cos (O.w (b+σ*s))) / 4) := by
  have h₁ : cos (O.w b) = 1 := by
    rw [hb]
    simp
  have h₂ : sin (O.w b) = 0 := by
    rw [hb]
    simpa using sin_add_int_mul_two_pi 0 n
  let D := O.out b σ hs h₁ h₂
  let w := fun t => σ*(O.w (b+σ*t) - O.w b)
  have hw (t) : cos (w t) = cos (O.w (b+σ*t)) ∧
      sin (w t) = σ*sin (O.w (b+σ*t)) := by
    unfold w
    rw [hb]
    rcases hs with rfl|rfl <;> simp [sin_sub_int_mul_two_pi,cos_sub_int_mul_two_pi]
  have dr (t) : D.r t = O.r (b+σ*t) := by
    simp only [D,out,Cart.r,r]
    rcases hs with rfl|rfl <;> simp
  have hx (t) : D.x t = D.r t * cos (w t) := by
    rw [dr,(hw t).1]
    exact (O.pol _).1
  have hy (t) : D.y t = D.r t * sin (w t) := by
    rw [dr,(hw t).2]
    change σ * O.y _ = _
    rw [(O.pol _).2]
    unfold r
    ring
  have hd (t) : HasDerivAt w (deriv w t) t :=
    (((((O.dw _).comp t (((hasDerivAt_id' t).const_mul σ).const_add b)).sub_const
      (O.w b)).const_mul σ).differentiableAt).hasDerivAt
  let A := D.path w (by simp [w]) (D.angle hd hx hy) (fun t => by
    rw [hy]; exact (mul_div_cancel_left₀ _ (D.pos t).ne').symm)
  have ht : A.w h = π := by
    change σ*(O.w (b+σ*h) - O.w b) = π
    rw [hh]
    rcases hs with rfl|rfl <;> ring
  obtain ⟨B,hm,hB⟩ := makeRef A
  have hr : A.r 0 = O.x b := by
    change D.r 0 = _
    rw [D.r0]
    simp [D,out]
  have hv : A.v 0 = σ*O.i b := by
    change D.v 0 = _
    rw [D.v0]
    simp [D,out]
  have hz : A.z 0 = O.j b := by
    change D.z 0 = _
    rw [D.z0]
    simp [D,out]
  have ha (t) : cos (A.w t) = cos (O.w (b+σ*t)) := (hw t).1
  simpa only [hB,hr,hv,hz,ha] using hm.half hc ht

lemma pair (hc : c ≠ 0) (b h : ℝ)
    (n : ℤ) (hb : O.w b = n*(2*π)) (hh : O.w (b+h) = O.w b + π) :
    c*(π/2) < c*(∫ s in (0:ℝ)..P, (1 + cos (O.w s))/4) := by
  have hp := O.half hc b 1 h (.inl rfl) n hb (by simpa using hh)
  have hm := O.half hc b (-1) (P-h) (.inr rfl) n hb (by
    have ht := O.turn (b + -1*(P-h))
    rw [show b + -1*(P-h) + P = b+h by ring,hh] at ht
    linarith)
  let f := fun s => (1 + cos (O.w s))/4
  have cf : Continuous f := (continuous_const.add (continuous_cos.comp (cont O.dw))).div_const _
  have fp : Periodic f P := fun t => by simp [f,O.turn,cos_add_two_pi]
  have hi : (∫ s in (0:ℝ)..h, (1 + cos (O.w (b+1*s)))/4) +
      (∫ s in (0:ℝ)..P-h, (1 + cos (O.w (b + -1*s)))/4) =
      ∫ s in (0:ℝ)..P, (1 + cos (O.w s))/4 := by
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg]
    change (∫ s in (0:ℝ)..h, f (b+s)) + (∫ s in (0:ℝ)..P-h, f (b-s)) = ∫ s in (0:ℝ)..P, f s
    rw [integral_comp_add_left f,integral_comp_sub_left f,add_zero,sub_zero,add_comm,
      integral_add_adjacent_intervals (cf.intervalIntegrable _ _) (cf.intervalIntegrable _ _)]
    simpa only [zero_add,show b-(P-h)+P = b+h by ring] using fp.intervalIntegral_add_eq (b-(P-h)) 0
  let g := fun v t => (1 + C (O.x b) v (O.j b) t)/4
  have hx : 0 < O.x b := by
    have hcos : cos (O.w b) = 1 := by rw [hb]; simp
    rw [(O.pol b).1,hcos,mul_one]
    exact O.pr _
  have hj : 0 < O.j b := by
    have hsin : sin (O.w b) = 0 := by rw [hb]; simpa using sin_add_int_mul_two_pi 0 n
    have hy : O.y b = 0 := by rw [(O.pol b).2,hsin,mul_zero]
    have d := O.det b
    rw [hy,zero_mul,sub_zero] at d
    exact pos_of_mul_pos_right d hx.le
  have cg (v : ℝ) : Continuous (g v) := by
    have hn (s) : √(Path.rad (O.x b) v (O.j b) s) ≠ 0 := by
      apply (sqrt_pos.mpr _).ne'
      unfold Path.rad
      by_cases h : sin s = 0
      · have hc' : cos s ≠ 0 := by
          have := sin_sq_add_cos_sq s
          rw [h] at this
          intro hz; rw [hz] at this; norm_num at this
        rw [h,mul_zero,add_zero]
        positivity
      positivity
    unfold g C
    apply Continuous.div_const
    apply continuous_const.add
    apply Continuous.div _ _ hn
    · unfold X; fun_prop
    · unfold Path.rad; fun_prop
  have hC (s) : g (-O.i b) (π-s) = 1/2 - g (O.i b) s := by
    have he : Path.rad (O.x b) (-O.i b) (O.j b) (π-s) =
        Path.rad (O.x b) (O.i b) (O.j b) s := by
      simp only [Path.rad,cos_pi_sub,sin_pi_sub]
      ring
    unfold g C
    rw [he]
    simp only [X,cos_pi_sub,sin_pi_sub]
    ring
  have eq := integral_comp_sub_left (a := (0:ℝ)) (b := π) (g (-O.i b)) π
  simp only [sub_self,sub_zero,hC] at eq
  rw [integral_sub intervalIntegrable_const ((cg _).intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul] at eq
  rw [one_mul] at hp
  rw [neg_one_mul] at hm
  rw [← hi]
  unfold g at eq
  linarith only [hp,hm,congrArg (fun x => c*x) eq]

lemma mean (hc : c ≠ 0) (hp : 0 < P) :
    c*(π/2) < c*((P + ∫ t in (0:ℝ)..P, cos (O.w t))/4) := by
  obtain ⟨m,hm,_⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos (0:ℝ) (O.w 0)
  rw [zsmul_eq_mul,zero_sub,← neg_mul,← Int.cast_neg] at hm
  have cw := cont O.dw
  obtain ⟨b,_,hb⟩ := intermediate_value_Icc hp.le cw.continuousOn
    (show (↑(-m) : ℝ)*(2*π) ∈ Icc (O.w 0) (O.w P) by
      have h := O.turn 0
      rw [zero_add] at h
      rw [h]
      exact ⟨hm.1,hm.2.le⟩)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show b ≤ b+P by linarith) cw.continuousOn
    (show O.w b + π ∈ Icc (O.w b) (O.w (b+P)) by
      rw [O.turn]; constructor <;> linarith [pi_pos])
  have H := O.pair hc b (t-b) (-m) hb (by rwa [show b+(t-b) = t by ring])
  have ccos : Continuous (fun t => cos (O.w t)) := continuous_cos.comp cw
  rw [intervalIntegral.integral_div, integral_add (intervalIntegrable_const (c := (1:ℝ)))
    (ccos.intervalIntegrable _ _),intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one] at H
  exact H

end Orbit
end OvalArc

theorem OMA.solution : OMA.R_aist_ovals_problem_benguria_loss_R2.H1 := by
  intro c P x y θ hc hP hd _ _ hp hw hs ht hxy hmean
  let O : OvalArc.Orbit (-c) P := {
    x := x
    y := y
    i := deriv x
    j := deriv y
    w := θ
    dx := fun t => (hd t).1
    dy := fun t => (hd t).2.1
    di := fun t => by apply (hd t).2.2.1.congr_deriv; ring
    dj := fun t => by apply (hd t).2.2.2.congr_deriv; ring
    pos := hp
    pol := hxy
    dw := hw
    spin := hs
    turn := ht }
  have hm : (∫ t in (0:ℝ)..P, cos (O.w t)) = 0 := by
    refine Eq.trans ?_ hmean
    apply integral_congr
    intro t _
    change cos (θ t) = x t / √(x t ^ 2 + y t ^ 2)
    exact (eq_div_iff (sqrt_pos.mpr (hp t)).ne').mpr
      (by rw [mul_comm]; exact (hxy t).1.symm)
  have h := O.mean (neg_ne_zero.mpr hc) hP
  have h' := O.flip.mean (neg_ne_zero.mpr (neg_ne_zero.mpr hc)) hP
  have hn : (∫ t in (0:ℝ)..P, cos (O.flip.w t)) = 0 := by
    simp only [OvalArc.Orbit.flip,cos_add_pi,intervalIntegral.integral_neg,hm,neg_zero]
  rw [hm] at h
  rw [hn] at h'
  linarith

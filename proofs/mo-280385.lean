import OMAStatements.S_mo_280385

/-!
# Closed approximation with sectional curvature bounded below
Source: https://mathoverflow.net/questions/280385/approximating-manifolds-with-boundary-by-closed-ones
Credit: @Cameron-Lyons

Take N = n+1 and K = min (k-1) 0. Here is the geometric
realization of the coordinate and metric statements proved below.

Fix η > 0. Take a smooth function f equal to signed distance near
the boundary, negative on the inside. This is obtained by cutting
off in a normal collar. Use the convention II(v,v) = g(∇ᵥν,v)
for outward normal ν. Local convexity gives II ≥ 0 (apply the
second derivative test to tangent geodesics in a local extension).
In g' = exp(2af)g the form becomes exp(af)(II + a g_tan) on the
boundary, since νf = 1 there. Thus make it strictly convex with
arbitrarily small a > 0. Smooth convergence on the compact domain
ensures sec(g') ≥ k-1/2. Length ratios lie between exp(±a‖f‖∞),
so the distance error is at most d(exp(a‖f‖∞)-1). Take it ≤ η.

Extend g' smoothly across the boundary by smooth chart extensions
and a partition of unity, keeping it positive in a neighborhood.
Use normal distance s for this NEW metric and adjoin 0 ≤ s ≤ w
to obtain Y. By compactness choose 0 < w ≤ min η (1/2) so that
sec ≥ k-1 there and the tangential Hessian of s is positive by
strict convexity. The normal row and column vanish. In coordinates
ds² + g_s we have ∂g_s/∂s = 2 Hess(s) on the parallel slices.
Projection from the exterior to s = 0 therefore decreases lengths
weakly. Together with the identity on X it is a length-decreasing
retraction (apply in collar charts to absolutely continuous paths).
Thus the original region is isometric for g' to its image in Y
with the intrinsic length distance. Take h = s outside and zero
inside. This verifies the metric and range conditions of collar.

The compact length space (X,g') has constant-speed minimizing
paths. These verify the first segment condition. Normal lines
verify the second. For the last condition take straight coordinate
segments in a small convex coordinate box, using signed normal
coordinates at the seam and at the outer edge. Their speeds are
bounded by a fixed constant times coordinate displacement. Their
heights are monotone because the positive part of an affine
function of one variable is monotone. In the interior h = 0.
For empty boundary simply take Y = X with h = 0 and any such w.

Shell is the level |z|² + bend(w,h) = w² in the product with a
Euclidean plane. Near the seam the same expression uses smooth
signed s, since the profile is identically zero for s ≤ 0. Extend
slightly past w. The level cannot go beyond w, and the squared
gradient there and everywhere on the level is q > 0. Thus by the
regular value theorem this is a smooth boundaryless manifold of
dimension n+1. It lies in the product with the closed disk of
radius w. For an orthonormal two-frame its horizontal projection
has squared area in [0,1] by contraction. Product curvature gives
A ≥ (k-1) area, including rank-deficient projections where A = 0.
Use H = Hess(s), D = ds ⊗ ds on horizontal projections, V the
vertical Gram form on the frame. Take H = D = 0 away from the
collar inside X. These forms are positive semidefinite and the
level Hessian on the frame is b H + c D + 2 V, with b,c the
first two derivatives. The Gauss equation gives precisely the
expression in levelGeometry, hence sec ≥ K.

For clarity on the metric identification, an arc controlled as
in test is continuous in the product and has product length at
most v(1)-v(0) by summing on partitions. On a smooth embedded
submanifold product arc length equals induced arc length. Indeed
in a sufficiently small chart both chord distances are between
1-ε and 1+ε times the norm of coordinate differences in the
tangent metric at the chart center, by smoothness and the local
graph representation. One may work in the extension past w,
since product distances in Y dominate those in the extension
and are bounded by induced lengths. Refine partitions and let ε
decrease to zero. Conversely a piecewise smooth path on the level
is controlled by its cumulative length. Thus test is exactly the
1-Lipschitz condition for the induced intrinsic distance. Distance
from a point is one such test, so the LUB is exactly that distance.
The proof constructs the metric and compact topology directly.

Finally take η = 1/(i+1) and choose the collar anew at each i.
The verified bound (3+π)η goes to zero. No uniform collar radius,
upper curvature bound or positive injectivity radius is required.
-/

namespace OMA.S_mo_280385

open Set Filter Function Metric Topology GromovHausdorff
open scoped Classical ContDiff Real

noncomputable section

/-! ## The smooth profile and the radius -/

variable {w : ℝ}

lemma factorPos (hw : 0 < w) : 0 < w^2 / expNegInvGlue w :=
  div_pos (sq_pos_of_pos hw) (expNegInvGlue.pos_of_pos hw)

lemma bendMono (hw : 0 < w) : Monotone (bend w) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (expNegInvGlue.monotone h) (factorPos hw).le

lemma bendSmooth (w : ℝ) : ContDiff ℝ ∞ (bend w) :=
  contDiff_const.mul expNegInvGlue.contDiff

lemma bendOff (w : ℝ) (t : ℝ) (ht : t ≤ 0) : bend w t = 0 := by
  rw [bend, expNegInvGlue.zero_of_nonpos ht, mul_zero]

lemma bendEnd (hw : 0 < w) : bend w w = w^2 :=
  div_mul_cancel₀ _ (expNegInvGlue.pos_of_pos hw).ne'

lemma bendAbove (hw : 0 < w) (t : ℝ) (ht : w < t) : w^2 < bend w t :=
  (bendEnd hw).symm.trans_lt (mul_lt_mul_of_pos_left (by simp [expNegInvGlue, not_le.2 hw,
    not_le.2 (hw.trans ht), inv_lt_inv₀ (hw.trans ht) hw, ht]) (factorPos hw))

lemma radiusSquare (hw : 0 < w) {t : ℝ} (ht : t ≤ w) :
    radius w t ^ 2 + bend w t = w^2 := by
  rw [radius, Real.sq_sqrt (sub_nonneg.2 ((bendMono hw ht).trans_eq (bendEnd hw)))]
  ring

lemma radiusBound (hw : 0 < w) (t : ℝ) : radius w t ≤ w :=
  Real.sqrt_le_iff.2 ⟨hw.le, sub_le_self _ (mul_nonneg (factorPos hw).le (expNegInvGlue.nonneg t))⟩

lemma radiusZero (hw : 0 < w) : radius w 0 = w := by
  rw [radius, bendOff w 0 le_rfl, sub_zero, Real.sqrt_sq hw.le]

lemma radiusAnti (hw : 0 < w) : Antitone (radius w) :=
  fun _ _ h => Real.sqrt_le_sqrt (sub_le_sub_left (bendMono hw h) _)

lemma radiusContinuous (w : ℝ) : Continuous (radius w) :=
  (continuous_const.sub (bendSmooth w).continuous).sqrt

/-! ## Convexity all the way to the seam -/

lemma bendFirst (w t : ℝ) :
    deriv (bend w) t = w^2 / expNegInvGlue w * ((t⁻¹)^2 * expNegInvGlue t) :=
  ((by simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 t :
    HasDerivAt expNegInvGlue ((t⁻¹)^2 * expNegInvGlue t) t).const_mul _).deriv

lemma slopeNonneg (hw : 0 < w) (t : ℝ) : 0 ≤ deriv (bend w) t := by
  rw [bendFirst]
  exact mul_nonneg (factorPos hw).le (mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _))

open Polynomial in
lemma convexBend {t : ℝ} (hw : 0 < w) (ht : t ∈ Icc (0:ℝ) w) (hw' : w ≤ 1/2) :
    0 ≤ deriv (deriv (bend w)) t := by
  have hi := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X^2) t
  have h : HasDerivAt (fun x => (x⁻¹)^2 * expNegInvGlue x)
      ((t⁻¹)^2 * ((t⁻¹)^2 - 2*t⁻¹) * expNegInvGlue t) t := by
    simpa [derivative_X_pow, one_add_one_eq_two] using hi
  rw [(funext (bendFirst w) : deriv (bend w) = _), (h.const_mul _).deriv]
  have h : 0 ≤ (t⁻¹)^2 - 2*t⁻¹ := by
    rcases ht.1.eq_or_lt with h0|h0
    · simp [← h0]
    have hi : 2 ≤ t⁻¹ := (le_inv_comm₀ (by norm_num) h0).mpr (by linarith [ht.2])
    nlinarith
  exact mul_nonneg (factorPos hw).le
    (mul_nonneg (mul_nonneg (sq_nonneg _) h) (expNegInvGlue.nonneg t))

/-! ## The regular level and its Gauss lower bound -/

lemma detNonneg {H : Form} (h : psd H) : 0 ≤ determinant H := by
  have := discrim_le_zero (a := H.1) (b := 2*H.2.1) (c := H.2.2)
    fun x => (h x 1).trans_eq (by ring)
  unfold discrim determinant at *
  linarith

lemma sumPSD {H D V : Form} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hh : psd H) (hd : psd D) (hv : psd V) :
    psd (b • H + c • D + (2:ℝ) • V) := fun x y => by
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith [mul_nonneg hb (hh x y), mul_nonneg hc (hd x y), hv x y]

lemma levelGood (k : ℝ) (hw : 0 < w) (hb : w ≤ 1/2) : levelGeometry k w := by
  refine ⟨bendSmooth _, bendOff _, bendEnd hw, bendAbove hw, fun t ht => ?_⟩
  have hgrad : 0 < 4 * radius w t ^ 2 + deriv (bend w) t ^ 2 := by
    rcases ht.1.eq_or_lt with rfl|h0
    · rw [radiusZero hw]
      positivity
    · rw [bendFirst]
      have := factorPos hw
      have := expNegInvGlue.pos_of_pos h0
      positivity
  refine ⟨radiusSquare hw ht.2, hgrad, fun A a H D V ha ha' hA hh hd hv => ?_⟩
  nlinarith [min_le_left (k-1) 0, min_le_right (k-1) 0,
    div_nonneg (detNonneg (sumPSD (slopeNonneg hw t) (convexBend hw ht hb) hh hd hv)) hgrad.le]

/-! ## Polar coordinates and rotation cost -/

variable {X Y : Type} [MetricSpace X] [MetricSpace Y] {e : X → Y} {h : Y → ℝ} {η : ℝ}

def phase (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma normPhase (t : ℝ) : ‖phase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def polar (h : Y → ℝ) (w : ℝ) (x : Y) (θ : ℝ) : Shell h w :=
  ⟨x, (radius w (h x) : ℂ) * phase θ, by simp [normPhase, radius]⟩

lemma shellExt {p q : Shell h w} (ha : p.base = q.base) (hb : p.point = q.point) :
    p = q := by
  cases p
  cases q
  simp_all

lemma polarArg (p : Shell h w) : polar h w p.base p.point.arg = p := by
  refine shellExt rfl ?_
  change ↑(radius w (h p.base)) * Complex.exp _ = p.point
  rw [← p.equation, Complex.norm_mul_exp_arg_mul_I]

lemma angleDist (hw : 0 < w) (x : Y) (a b : ℝ) :
    dist (polar h w x a).point (polar h w x b).point ≤ w * |a-b| := by
  have hh : phase a - phase b = (Complex.exp (Complex.I * ↑(a-b)) - 1) * phase b := by
    rw [sub_mul, one_mul]
    unfold phase
    rw [← Complex.exp_add, Complex.ofReal_sub]
    congr 2
    ring
  dsimp only [polar]
  rw [dist_eq_norm, ← mul_sub, norm_mul, hh, norm_mul, normPhase, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ radius w (h x) from Real.sqrt_nonneg _)]
  exact mul_le_mul (radiusBound hw _) Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _) hw.le

lemma radialDist (x z : Y) (a : ℝ) :
    dist (polar h w x a).point (polar h w z a).point =
      |radius w (h x) - radius w (h z)| := by
  dsimp only [polar]
  rw [dist_eq_norm, ← sub_mul, norm_mul, normPhase, mul_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]

/-! ## Controlled lifts of monotone paths -/

lemma chordUpper (p q : Shell h w) :
    chord p q ≤ dist p.base q.base + dist p.point q.point :=
  Real.sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [mul_nonneg (dist_nonneg (x := p.base) (y := q.base))
      (dist_nonneg (x := p.point) (y := q.point))]⟩

lemma chordPolar (hw : 0 < w) (x y : Y) (θ φ : ℝ) :
    chord (polar h w x θ) (polar h w y φ) ≤
      dist x y + (|radius w (h x) - radius w (h y)| + w * |θ - φ|) :=
  (chordUpper _ _).trans (add_le_add le_rfl ((dist_triangle _ (polar h w y θ).point _).trans
    (add_le_add (radialDist x y θ).le (angleDist hw y θ φ))))

lemma pathBound (hw : 0 < w) (hc : Continuous h) {f : Shell h w → ℝ} (hf : test f)
    {x y : Y} {L : ℝ} (hs : segment h x y L) (θ φ : ℝ) :
    |f (polar h w x θ) - f (polar h w y φ)| ≤
      L + (|radius w (h x) - radius w (h y)| + w * |θ - φ|) := by
  obtain ⟨g,hx,hy,hg,hmon,hspeed⟩ := hs
  let r := fun t => radius w (h (g t))
  let α := fun t => θ + t * (φ - θ)
  let v := fun t => L*t + (|r 0 - r t| + w * |θ-φ| * t)
  let z := fun t => polar h w (g t) (α t)
  have hh : ∀ a ∈ interval, ∀ b ∈ interval, a ≤ b → chord (z a) (z b) ≤ v b - v a := by
    intro a ha b hb hab
    have h0 : (0:ℝ) ∈ interval := ⟨le_rfl,zero_le_one⟩
    have h1 := (abs_add_eq_add_abs_iff (r 0 - r a) (r a - r b)).2 (hmon.imp
      (fun hm => ⟨sub_nonneg.2 (radiusAnti hw (hm h0 ha ha.1)),
        sub_nonneg.2 (radiusAnti hw (hm ha hb hab))⟩)
      fun hm => ⟨sub_nonpos.2 (radiusAnti hw (hm h0 ha ha.1)),
        sub_nonpos.2 (radiusAnti hw (hm ha hb hab))⟩)
    rw [sub_add_sub_cancel] at h1
    have h2 : α a - α b = (θ - φ) * (b - a) := by
      simp only [α]
      ring
    have h3 : chord (z a) (z b) ≤ dist (g a) (g b) + (|r a - r b| + w * |α a - α b|) :=
      chordPolar hw _ _ _ _
    rw [h2, abs_mul, abs_of_nonneg (sub_nonneg.2 hab)] at h3
    simp only [v]
    linarith [hspeed a ha b hb hab]
  simpa [z,v,r,α,hx,hy] using hf z v ((continuousOn_const.mul continuousOn_id).add
    ((continuousOn_const.sub (((radiusContinuous w).comp hc).comp_continuousOn hg)).abs.add
      (continuousOn_const.mul continuousOn_id))) hh

/-! ## Intrinsic distance by real tests -/

def values (p q : Shell h w) := {a : ℝ | ∃ f, test f ∧ a = |f p - f q|}

lemma projValue {Z : Type} [MetricSpace Z] (proj : Shell h w → Z)
    (hh : ∀ p q, dist (proj p) (proj q) ≤ chord p q) (p q : Shell h w) :
    dist (proj p) (proj q) ∈ values p q :=
  ⟨fun a => dist (proj a) (proj q), fun _ _ _ hlen => (abs_dist_sub_le _ _ _).trans
    ((hh _ _).trans (hlen 0 ⟨le_rfl,zero_le_one⟩ 1 ⟨zero_le_one,le_rfl⟩ zero_le_one)), by simp⟩

lemma baseValue (p q : Shell h w) : dist p.base q.base ∈ values p q :=
  projValue Shell.base (fun _ _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))) p q

lemma pointValue (p q : Shell h w) : dist p.point q.point ∈ values p q :=
  projValue Shell.point (fun _ _ => Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))) p q

lemma metricFromTests (hb : ∀ p q : Shell h w, BddAbove (values p q)) :
    ∃ (_ : MetricSpace (Shell h w)), intrinsic h w := by
  let d := fun p q : Shell h w => sSup (values p q)
  have hl : ∀ p q, IsLUB (values p q) (d p q) :=
    fun p q => isLUB_csSup ⟨_,baseValue _ _⟩ (hb p q)
  have hsym : ∀ p q, d p q ≤ d q p := fun p q =>
    (hl p q).2 fun a ⟨f,hf,ha⟩ => (hl q p).1 ⟨f,hf,ha.trans (abs_sub_comm _ _)⟩
  exact ⟨{
    dist := d
    dist_self := fun p => le_antisymm ((hl p p).2 fun a ⟨f,hf,ha⟩ => by simp [ha])
      (dist_nonneg.trans ((hl p p).1 (baseValue _ _)))
    dist_comm := fun p q => le_antisymm (hsym p q) (hsym q p)
    dist_triangle := fun p q z => (hl p z).2 fun a ⟨f,hf,ha⟩ => ha ▸ (abs_sub_le _ (f q) _).trans
      (add_le_add ((hl p q).1 ⟨f,hf,rfl⟩) ((hl q z).1 ⟨f,hf,rfl⟩))
    eq_of_dist_eq_zero := fun hpq =>
      shellExt (dist_le_zero.1 (((hl _ _).1 (baseValue _ _)).trans_eq hpq))
        (dist_le_zero.1 (((hl _ _).1 (pointValue _ _)).trans_eq hpq)) }, hl⟩

/-! ## Projection and a distance-preserving section -/

lemma coreLength (hw : 0 < w) (c : collar e h η w) {f : Shell h w → ℝ} (hf : test f)
    (x z : X) :
    |f (polar h w (e x) 0) - f (polar h w (e z) 0)| ≤ dist (e x) (e z) := by
  simpa [c.2.2.1 x, c.2.2.1 z] using pathBound hw c.1 hf (c.2.2.2.2.1 x z) 0 0

lemma reachCore (hw : 0 < w) (c : collar e h η w) (p : Shell h w) :
    ∃ x : X, ∀ f : Shell h w → ℝ, test f →
      |f p - f (polar h w (e x) 0)| ≤ (2 + π)*w := by
  obtain ⟨x,hx⟩ := c.2.2.2.2.2.1 p.base
  refine ⟨x,fun f hf => ?_⟩
  have := pathBound hw c.1 hf hx p.point.arg 0
  rw [polarArg, sub_zero, c.2.2.1 x, radiusZero hw,
    abs_of_nonpos (sub_nonpos.2 (radiusBound hw _))] at this
  have := mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi p.point) hw.le
  have : 0 ≤ radius w (h p.base) := Real.sqrt_nonneg _
  linarith

lemma collarMetric (hw : 0 < w) (c : collar e h η w) :
    ∃ (_ : MetricSpace (Shell h w)), intrinsic h w := by
  refine metricFromTests fun p q => ?_
  obtain ⟨x,hx⟩ := reachCore hw c p
  obtain ⟨z,hz⟩ := reachCore hw c q
  refine ⟨(2+π)*w + (dist (e x) (e z) + (2+π)*w), ?_⟩
  rintro b ⟨f,hf,rfl⟩
  exact (abs_sub_le _ (f (polar h w (e x) 0)) _).trans
    (add_le_add (hx f hf) ((abs_sub_le _ (f (polar h w (e z) 0)) _).trans
      (add_le_add (coreLength hw c hf x z) ((abs_sub_comm _ _).trans_le (hz f hf)))))

/-! ## Continuity of the parametrization and compactness -/

variable [MetricSpace (Shell h w)]

lemma coreDist (hw : 0 < w) (c : collar e h η w) (hi : intrinsic h w) (x z : X) :
    dist (polar h w (e x) 0) (polar h w (e z) 0) = dist (e x) (e z) :=
  le_antisymm ((hi _ _).2 fun b ⟨f,hf,hb⟩ => hb ▸ coreLength hw c hf x z)
    ((hi _ _).1 (baseValue _ _))

lemma polarEstimate (hw : 0 < w) (hc : Continuous h) (hi : intrinsic h w)
    {y z : Y} {L : ℝ} (hs : segment h y z L) (θ φ : ℝ) :
    dist (polar h w y θ) (polar h w z φ) ≤
      L + (|radius w (h y) - radius w (h z)| + w * |θ-φ|) :=
  (hi _ _).2 fun b ⟨f,hf,hb⟩ => hb ▸ pathBound hw hc hf hs θ φ

lemma polarContinuous (hw : 0 < w) (c : collar e h η w) (hi : intrinsic h w) :
    Continuous (fun p : Y × ℝ => polar h w p.1 p.2) := by
  refine Metric.continuous_iff'.2 ?_
  rintro ⟨x,t⟩ ε hε
  have hrad : Continuous (fun p : Y × ℝ => radius w (h p.1)) :=
    (radiusContinuous w).comp (c.1.comp continuous_fst)
  filter_upwards [(continuous_fst.tendsto (x,t)).eventually (c.2.2.2.2.2.2 x (ε/4) (by positivity)),
    Metric.tendsto_nhds.mp (hrad.tendsto (x,t)) (ε/4) (by positivity),
    Metric.tendsto_nhds.mp (continuous_snd.tendsto (x,t)) (ε/4/w) (by positivity)] with p hp hq hu
  rw [Real.dist_eq,abs_sub_comm] at hq hu
  have ht : w * |t - p.2| < ε/4 := (lt_div_iff₀' hw).mp hu
  rw [dist_comm]
  exact (polarEstimate hw c.1 hi hp t p.2).trans_lt (by linarith)

lemma shellCompact [CompactSpace Y] (hw : 0 < w) (c : collar e h η w)
    (hi : intrinsic h w) : CompactSpace (Shell h w) := by
  have hs : (fun p : Y × ℝ => polar h w p.1 p.2) '' (univ ×ˢ Icc (-π) π) = univ :=
    eq_univ_of_forall fun p => ⟨(p.base,p.point.arg),
      ⟨trivial,(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩, polarArg p⟩
  exact ⟨hs ▸ (isCompact_univ.prod isCompact_Icc).image (polarContinuous hw c hi)⟩

/-! ## A quantitative Gromov-Hausdorff bound -/

variable [CompactSpace X] [Nonempty X] [Nonempty (Shell h w)] [CompactSpace (Shell h w)]

lemma distanceEstimate (hw : 0 < w) (hwη : w ≤ η) (c : collar e h η w)
    (hi : intrinsic h w) : ghDist X (Shell h w) ≤ (3 + π)*η := by
  refine (ghDist_le_of_approx_subsets (s := univ) (ε₂ := η) (ε₃ := (2+π)*w)
    (fun x => polar h w (e x.1) 0) (fun x => ⟨x,trivial,(dist_self _).le⟩)
    (fun p => ?_) fun x y => ?_).trans ?_
  · obtain ⟨x,hx⟩ := reachCore hw c p
    exact ⟨⟨x,trivial⟩, (hi _ _).2 fun a ⟨f,hf,ha⟩ => ha ▸ hx f hf⟩
  · rw [coreDist hw c hi]
    exact c.2.2.2.1 _ _
  · linarith [mul_le_mul_of_nonneg_left hwη (show 0 ≤ 2 + π by positivity)]

end

end OMA.S_mo_280385

open OMA.S_mo_280385

theorem OMA.solution : type_of% @OMA.S_mo_280385.main := by
  intro k η w hw hw' hwη
  refine ⟨levelGood k hw hw', ?_⟩
  intro X Y _ _ hX _ _ e h c
  obtain ⟨mm,hi⟩ := collarMetric hw c
  have hne : Nonempty (Shell h w) := ⟨polar h w (e hX.some) 0⟩
  have hco := shellCompact hw c hi
  exact ⟨mm,hne,hco,hi,distanceEstimate hw hwη c hi⟩

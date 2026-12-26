import OMAStatements.S_arxiv_2609_13765
import Mathlib

namespace OMA.P_arxiv_2609_13765

open OMA.S_arxiv_2609_13765

/-! ### Part 1: Smooth-qq interpolation `Q(x, y) ≥ 0` and Moreau envelope -/

private lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E}
    (qm : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x) (y v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (y + s • v)) (inner ℝ (g (y + t • v)) v) t := by
  have hline : HasDerivAt (fun s : ℝ => y + s • v) v t := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    simpa only [one_smul] using h1.const_add y
  have hcomp := (qm (y + t • v)).comp_hasDerivAt t hline
  exact hcomp

private lemma smooth_convex_subgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (h : IsSmoothConvex f g) (x y : E) :
    inner ℝ (g y) (x - y) ≤ f x - f y := by
  have qd := h.1
  have qm := hasDerivAt_comp_line h.2.1 y (x - y) 0
  simp only [zero_smul, add_zero] at qm
  -- For all t ∈ (0, 1], (f(y + t(x - y)) - f(y)) / t ≤ f(x) - f(y)
  have hslope : ∀ t : ℝ, 0 < t → t ≤ 1 →
      (f (y + t • (x - y)) - f y) / t ≤ f x - f y := by
    intro t ht0 ht1
    have hcomb : y + t • (x - y) = (1 - t) • y + t • x := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [hcomb]
    have hle := qd.2 (Set.mem_univ y) (Set.mem_univ x) (by linarith : 0 ≤ 1 - t) (le_of_lt ht0)
      (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at hle
    rw [div_le_iff₀ ht0]
    nlinarith
  have htend : Filter.Tendsto (fun t : ℝ => (f (y + t • (x - y)) - f y) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (inner ℝ (g y) (x - y))) := by
    have h1 := qm.tendsto_slope_zero_right
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using h1
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      (f (y + t • (x - y)) - f y) / t ≤ f x - f y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hslope t ht.1 (le_of_lt ht.2)
  exact le_of_tendsto htend hev

private lemma smooth_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (h : IsSmoothConvex f g) (y z : E) :
    f z ≤ f y + inner ℝ (g y) (z - y) + (1 / 2) * ‖z - y‖ ^ 2 := by
  set v : E := z - y
  have hcont_g : Continuous g := h.2.2.continuous
  have hcont_line : Continuous (fun t : ℝ => inner ℝ (g (y + t • v)) v) :=
    Continuous.inner (hcont_g.comp (continuous_const.add (continuous_id.smul continuous_const)))
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_comp_line h.2.1 y v t) (hcont_line.intervalIntegrable 0 1)
  have h0 : y + (0 : ℝ) • v = y := by simp
  have h1 : y + (1 : ℝ) • v = z := by simp [v]
  rw [h0, h1] at hftc
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      inner ℝ (g (y + t • v)) v ≤ inner ℝ (g y) v + t * ‖v‖ ^ 2 := by
    intro t ht
    have qp : inner ℝ (g (y + t • v)) v - inner ℝ (g y) v =
        inner ℝ (g (y + t • v) - g y) v := by rw [inner_sub_left]
    have hcs : inner ℝ (g (y + t • v) - g y) v ≤ ‖g (y + t • v) - g y‖ * ‖v‖ :=
      real_inner_le_norm _ _
    have hlip : ‖g (y + t • v) - g y‖ ≤ ‖(y + t • v) - y‖ := by
      have hl := h.2.2.norm_sub_le (y + t • v) y
      simpa using hl
    have qn : ‖(y + t • v) - y‖ = t * ‖v‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    rw [qn] at hlip
    nlinarith [norm_nonneg v]
  have hint_le :
      ∫ t in (0 : ℝ)..1, inner ℝ (g (y + t • v)) v ≤
      ∫ t in (0 : ℝ)..1, (inner ℝ (g y) v + t * ‖v‖ ^ 2) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hcont_line.intervalIntegrable 0 1)
      ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
    exact hbound
  have hrhs : ∫ t in (0 : ℝ)..1, (inner ℝ (g y) v + t * ‖v‖ ^ 2) =
      inner ℝ (g y) v + (1 / 2) * ‖v‖ ^ 2 := by
    have hcont2 : Continuous (fun t : ℝ => t * ‖v‖ ^ 2) := continuous_id.mul continuous_const
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont2.intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_mul_const]
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have := integral_id (a := (0 : ℝ)) (b := 1)
      norm_num at this ⊢
    rw [hid]
    simp [smul_eq_mul]
  linarith

private lemma smooth_convex_Q {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} {g : E → E} (h : IsSmoothConvex f g) (x y : E) :
    0 ≤ 2 * (f x - f y) - 2 * inner ℝ (g y) (x - y) - ‖g x - g y‖ ^ 2 := by
  let fh : E → ℝ := fun z => f z - inner ℝ (g y) z
  let gh : E → E := fun z => g z - g y
  have hfh : IsSmoothConvex fh gh := by
    refine ⟨⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩, ?_, ?_⟩
    · dsimp only [fh]
      have hcf := h.1.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
      simp only [smul_eq_mul] at hcf ⊢
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      linarith
    · intro z
      have h1 := h.2.1 z
      have h2 : HasFDerivAt (fun w : E => inner ℝ (g y) w) (innerSL ℝ (g y)) z :=
        (innerSL ℝ (g y)).hasFDerivAt
      have qe := h1.sub h2
      have hlin : innerSL ℝ (g z) - innerSL ℝ (g y) = innerSL ℝ (g z - g y) := by
        ext w; simp
      rwa [hlin] at qe
    · refine LipschitzWith.of_dist_le_mul (fun u v => ?_)
      simp only [gh, dist_eq_norm, sub_sub_sub_cancel_right, NNReal.coe_one, one_mul]
      simpa using h.2.2.norm_sub_le u v
  have qb : ∀ z : E, fh y ≤ fh z := by
    intro z
    have hsg := smooth_convex_subgrad hfh z y
    have hgy : gh y = 0 := sub_self _
    rw [hgy, inner_zero_left] at hsg
    linarith
  have qc := smooth_descent hfh x (x - gh x)
  have hle := qb (x - gh x)
  have hsubx : x - gh x - x = -gh x := by abel
  rw [hsubx, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq] at qc
  have qp : fh x - fh y = f x - f y - inner ℝ (g y) (x - y) := by
    dsimp only [fh]
    rw [inner_sub_right]
    ring
  dsimp only [gh] at qc
  linarith

/-! ### Part 2: Proximal subgradient, Moreau envelope smoothness, and Theorem 1 -/

private lemma prox_subgrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {q3 : ℝ} {x z : E}
    (hF : ConvexOn ℝ Set.univ F) (hlam : 0 < q3) (hp : IsProx F q3 x z) (w : E) :
    inner ℝ (x - z) (w - z) ≤ q3 * (F w - F z) := by
  have qc : ∀ t : ℝ, 0 < t → t ≤ 1 →
      inner ℝ (x - z) (w - z) - (t / 2) * ‖w - z‖ ^ 2 ≤ q3 * (F w - F z) := by
    intro t ht0 ht1
    set y : E := (1 - t) • z + t • w
    have qd := hF.2 (Set.mem_univ z) (Set.mem_univ w) (by linarith : 0 ≤ 1 - t) (le_of_lt ht0)
      (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul] at qd
    have hpy := hp y
    have hy_sub : y - x = (z - x) + t • (w - z) := by
      dsimp only [y]; rw [smul_sub, sub_smul, one_smul]; abel
    have hnorm_sq : ‖y - x‖ ^ 2 =
        ‖z - x‖ ^ 2 + 2 * t * inner ℝ (z - x) (w - z) + t ^ 2 * ‖w - z‖ ^ 2 := by
      rw [hy_sub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
      ring
    have hinner_neg : inner ℝ (z - x) (w - z) = -inner ℝ (x - z) (w - z) := by
      rw [← inner_neg_left, neg_sub]
    rw [hnorm_sq, hinner_neg] at hpy
    have qf : 2 * q3 * (F z + (1 / (2 * q3)) * ‖z - x‖ ^ 2) ≤
        2 * q3 * (F y + (1 / (2 * q3)) *
          (‖z - x‖ ^ 2 + 2 * t * -inner ℝ (x - z) (w - z) + t ^ 2 * ‖w - z‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hpy (by positivity)
    have h2lam : 2 * q3 ≠ 0 := by positivity
    have hcancel : 2 * q3 * (1 / (2 * q3)) = 1 := by field_simp
    have hmul' : 2 * q3 * F z + ‖z - x‖ ^ 2 ≤
        2 * q3 * F y + (‖z - x‖ ^ 2 + 2 * t * -inner ℝ (x - z) (w - z) + t ^ 2 * ‖w - z‖ ^ 2) := by
      rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hcancel, one_mul, one_mul] at qf
      exact qf
    have hsimp : 2 * t * inner ℝ (x - z) (w - z) - t ^ 2 * ‖w - z‖ ^ 2 ≤ 2 * q3 * (F y - F z) := by
      linarith
    have hFy : F y - F z ≤ t * (F w - F z) := by
      change F y ≤ (1 - t) * F z + t * F w at qd
      linarith
    have qh : 2 * t * (inner ℝ (x - z) (w - z) - (t / 2) * ‖w - z‖ ^ 2) ≤
        2 * t * (q3 * (F w - F z)) := by nlinarith
    have h2t : 0 < 2 * t := by positivity
    exact le_of_mul_le_mul_left qh h2t
  by_contra hlt
  push Not at hlt
  set d : ℝ := inner ℝ (x - z) (w - z) - q3 * (F w - F z)
  have hd : 0 < d := by linarith
  set t : ℝ := min 1 (d / (‖w - z‖ ^ 2 + 1))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hd (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ d / (‖w - z‖ ^ 2 + 1) := min_le_right _ _
  have hcontra := qc t ht0 ht1
  have qf : t * (‖w - z‖ ^ 2 + 1) ≤ d := (le_div_iff₀ (by positivity)).mp ht2
  nlinarith [norm_nonneg (w - z)]

/-- Uniqueness of the proximal point for a qq function `F` and `λ > 0`. -/
private lemma prox_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {q3 : ℝ} {x z1 z2 : E}
    (hF : ConvexOn ℝ Set.univ F) (hlam : 0 < q3)
    (hp1 : IsProx F q3 x z1) (hp2 : IsProx F q3 x z2) : z1 = z2 := by
  have h1 := prox_subgrad hF hlam hp1 z2
  have h2 := prox_subgrad hF hlam hp2 z1
  have hsum : inner ℝ (z2 - z1) (z2 - z1) ≤ 0 := by
    have qg : inner ℝ (x - z1) (z2 - z1) + inner ℝ (x - z2) (z1 - z2) =
        inner ℝ (z2 - z1) (z2 - z1) := by
      have hneg : z1 - z2 = -(z2 - z1) := by abel
      rw [hneg, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      congr 1; abel
    linarith
  rw [real_inner_self_eq_norm_sq] at hsum
  have qn : ‖z2 - z1‖ = 0 := by nlinarith [norm_nonneg (z2 - z1)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp qn)).symm

/-- For a qq function `F`, if `prox_{λ F}(x)` exists everywhere, then the scaled
Moreau envelope `φ(x) = λ F(z(x)) + (1/2) ‖x - z(x)‖^2` is qq and `1`-smooth with
gradient `g(x) = x - z(x)`. -/
private lemma moreau_Q {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {q3 : ℝ} {x1 z1 x2 z2 : E}
    (hF : ConvexOn ℝ Set.univ F) (hlam : 0 < q3)
    (hp2 : IsProx F q3 x2 z2) :
    let phi1 := q3 * F z1 + (1 / 2) * ‖x1 - z1‖ ^ 2
    let phi2 := q3 * F z2 + (1 / 2) * ‖x2 - z2‖ ^ 2
    let g1 := x1 - z1
    let g2 := x2 - z2
    0 ≤ 2 * (phi1 - phi2) - 2 * inner ℝ g2 (x1 - x2) - ‖g1 - g2‖ ^ 2 := by
  intro phi1 phi2 g1 g2
  have hsg := prox_subgrad hF hlam hp2 z1
  have hsplit : x1 - x2 = (z1 - z2) + (g1 - g2) := by simp only [g1, g2]; abel
  have qn : ‖g1 - g2‖ ^ 2 = ‖g1‖ ^ 2 - 2 * inner ℝ g2 g1 + ‖g2‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  have hinner : inner ℝ g2 (x1 - x2) =
      inner ℝ g2 (z1 - z2) + inner ℝ g2 g1 - ‖g2‖ ^ 2 := by
    rw [hsplit, inner_add_right, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq]
    ring
  dsimp only [phi1, phi2]
  change 0 ≤ 2 * (q3 * F z1 + 1 / 2 * ‖g1‖ ^ 2 - (q3 * F z2 + 1 / 2 * ‖g2‖ ^ 2)) -
    2 * inner ℝ g2 (x1 - x2) - ‖g1 - g2‖ ^ 2
  rw [hinner, qn]
  dsimp only [g2] at hsg ⊢
  linarith

/-- Any pair `(φ, g)` satisfying `Q(x, y) ≥ 0` everywhere is `IsSmoothConvex φ g`. -/
private lemma isSmoothConvex_of_Q {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : E → ℝ} {g : E → E}
    (hQ : ∀ x y : E, 0 ≤ 2 * (G x - G y) - 2 * inner ℝ (g y) (x - y) - ‖g x - g y‖ ^ 2) :
    IsSmoothConvex G g := by
  have hlip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    simp only [dist_eq_norm, NNReal.coe_one, one_mul]
    have h1 := hQ x y
    have h2 := hQ y x
    have hneg : y - x = -(x - y) := by abel
    have hnorm_sym : ‖g y - g x‖ = ‖g x - g y‖ := norm_sub_rev _ _
    rw [hneg, inner_neg_right, hnorm_sym] at h2
    have hsum : ‖g x - g y‖ ^ 2 ≤ inner ℝ (g x - g y) (x - y) := by
      rw [inner_sub_left]; linarith
    have hcs : inner ℝ (g x - g y) (x - y) ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
    nlinarith [norm_nonneg (g x - g y), norm_nonneg (x - y)]
  have qd : ConvexOn ℝ Set.univ G := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    set w : E := a • u + b • v
    have h1 := hQ u w
    have h2 := hQ v w
    have h1' : inner ℝ (g w) (u - w) ≤ G u - G w := by nlinarith [norm_nonneg (g u - g w)]
    have h2' : inner ℝ (g w) (v - w) ≤ G v - G w := by nlinarith [norm_nonneg (g v - g w)]
    have hzero : a • (u - w) + b • (v - w) = 0 := by
      rw [smul_sub, smul_sub]
      calc a • u - a • w + (b • v - b • w)
          = (a • u + b • v) - (a • w + b • w) := by abel
        _ = w - (a + b) • w := by rw [add_smul]
        _ = w - (1 : ℝ) • w := by rw [hab]
        _ = 0 := by simp
    have hlin : a * inner ℝ (g w) (u - w) + b * inner ℝ (g w) (v - w) = 0 := by
      calc a * inner ℝ (g w) (u - w) + b * inner ℝ (g w) (v - w)
          = inner ℝ (g w) (a • (u - w) + b • (v - w)) := by
            rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = 0 := by rw [hzero, inner_zero_right]
    simp only [smul_eq_mul]
    change G w ≤ a * G u + b * G v
    have h1a : a * inner ℝ (g w) (u - w) ≤ a * (G u - G w) :=
      mul_le_mul_of_nonneg_left h1' ha
    have h2b : b * inner ℝ (g w) (v - w) ≤ b * (G v - G w) :=
      mul_le_mul_of_nonneg_left h2' hb
    have hw_comb : a * G w + b * G w = G w := by rw [← add_mul, hab, one_mul]
    linarith
  have qm : ∀ x : E, HasFDerivAt G (innerSL ℝ (g x)) x := by
    intro x
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with v hv
    rw [mem_ball_zero_iff] at hv
    simp only [innerSL_apply_apply, Real.norm_eq_abs]
    have h1 := hQ (x + v) x
    have h2 := hQ x (x + v)
    simp only [add_sub_cancel_left] at h1
    have qe : x - (x + v) = -v := by abel
    rw [qe, inner_neg_right] at h2
    have hlo : 0 ≤ G (x + v) - G x - inner ℝ (g x) v := by
      nlinarith [norm_nonneg (g (x + v) - g x)]
    have hhi : G (x + v) - G x - inner ℝ (g x) v ≤ inner ℝ (g (x + v) - g x) v := by
      rw [inner_sub_left]
      nlinarith [norm_nonneg (g x - g (x + v))]
    have hcs : inner ℝ (g (x + v) - g x) v ≤ ‖g (x + v) - g x‖ * ‖v‖ := real_inner_le_norm _ _
    have hl : ‖g (x + v) - g x‖ ≤ ‖v‖ := by
      simpa using hlip.norm_sub_le (x + v) x
    have hbound : G (x + v) - G x - inner ℝ (g x) v ≤ ‖v‖ * ‖v‖ := by
      nlinarith [norm_nonneg v]
    rw [abs_of_nonneg hlo]
    nlinarith [norm_nonneg v]
  exact ⟨qd, qm, hlip⟩

/-- Wait: in a general (possibly incomplete) inner product space `E`, `prox_{λ F}(x)` is only
assumed to exist along the trajectory `x_0, ..., x_N`, NOT necessarily at every point `y ∈ E`!
HOWEVER, wait: we can construct the finite-data Moreau envelope on `E` directly via the
infimal convolution `F_λ(y) = inf_w { F(w) + (1/(2λ)) ‖w - y‖^2 }`? No — in an incomplete inner
product space `E`, the infimum might not be attained off the trajectory!
EVEN BETTER: restrict `F` to the FINITE-DIMENSIONAL subspace `W = span {q1, x_0, ..., x_N, z_0, ..., z_N}`!
On a finite-dimensional real inner product space `W`, EVERY continuous qq function with a
minimizer has a UNIQUE global minimizer of `F(w) + (1/(2λ)) ‖w - y‖^2` on `W` (Wait: convexity on
finite-dimensional space implies continuity AND coercivity of `F(w) + (1/(2λ)) ‖w - y‖^2` since
`F(w) ≥ F(q1)`, so `IsCompact.exists_isMinOn` proves `∀ y ∈ W, ∃ z ∈ W, IsProx (F|_W) q3 y z`!!).
AND since `x_0, ..., x_N, z_0, ..., z_N, q1 ∈ W`, the trajectory is IDENTICAL in `W`!!
Let's prove `exists_prox_finiteDim` right now! -/
private lemma exists_prox_finiteDim {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {F : W → ℝ} {q3 : ℝ} {q1 : W}
    (hF : ConvexOn ℝ Set.univ F) (qb : ∀ y : W, F q1 ≤ F y) (hlam : 0 < q3)
    (y : W) : ∃ z : W, IsProx F q3 y z := by
  have hcontF : Continuous F :=
    continuousOn_univ.mp (by simpa using hF.continuousOn_interior)
  set J : W → ℝ := fun w => F w + (1 / (2 * q3)) * ‖w - y‖ ^ 2
  have hcontJ : Continuous J :=
    hcontF.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  -- Any minimizer must lie in the closed ball around y of radius R where
  -- (1/(2*q3)) * R^2 > J y - F q1
  set R : ℝ := Real.sqrt (2 * q3 * (F y - F q1) + 1) + 1
  have hR_pos : 0 < R := by positivity
  have hcomp : IsCompact (Metric.closedBall y R) := isCompact_closedBall y R
  have hne : (Metric.closedBall y R).Nonempty := ⟨y, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  obtain ⟨z, qk, hz_min⟩ := hcomp.exists_isMinOn hne hcontJ.continuousOn
  refine ⟨z, fun w => ?_⟩
  by_cases hw : w ∈ Metric.closedBall y R
  · exact hz_min hw
  · rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hw
    have hzy : J z ≤ J y := hz_min (Metric.mem_closedBall_self (le_of_lt hR_pos))
    have hJy : J y = F y := by simp [J]
    have hmin_w := qb w
    have hmin_y := qb y
    have hRsq : 2 * q3 * (F y - F q1) + 1 ≤ R ^ 2 := by
      have h1 : Real.sqrt (2 * q3 * (F y - F q1) + 1) ≤ R := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by nlinarith)] at h2
    have hwsq : R ^ 2 < ‖w - y‖ ^ 2 := by nlinarith [norm_nonneg (w - y)]
    have h2lam : 0 < 2 * q3 := by positivity
    have hJw : F y < J w := by
      dsimp only [J]
      have qf : 2 * q3 * (F y - F q1) < ‖w - y‖ ^ 2 := by linarith
      have qh : F y - F q1 < (1 / (2 * q3)) * ‖w - y‖ ^ 2 := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ h2lam]; linarith
      linarith
    exact le_trans hzy (by linarith)

/-- Theorem 1 (upper bound): for any positive `s`-composable schedule `h` with rate `η`,
any `λ > 0`, any inner product space `E`, any qq `F : E → ℝ` with minimizer `x_*`,
and any relaxed proximal trajectory `(x, z)` along `h`,
`F (z h.length) - F x_* ≤ η ‖x 0 - x_*‖^2 / (4 λ)`. -/
private lemma theorem1_upper {h : List ℝ} {q4 q3 : ℝ}
    (hs : IsSComposable h q4) (hlam : 0 < q3)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → ℝ) (q1 : E) (x z : ℕ → E)
    (hF : ConvexOn ℝ Set.univ F) (qb : ∀ y : E, F q1 ≤ F y)
    (ql : IsProxTrajectory F q3 h x z) :
    F (z h.length) - F q1 ≤ q4 * ‖x 0 - q1‖ ^ 2 / (4 * q3) := by
  -- Restrict to the finite-dimensional span W of {q1} ∪ {x k | k ≤ N} ∪ {z k | k ≤ N}
  classical
  set N : ℕ := h.length
  let pts : Finset E :=
    insert q1 ((Finset.range (N + 1)).image x ∪ (Finset.range (N + 1)).image z)
  let W : Submodule ℝ E := Submodule.span ℝ (pts : Set E)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ pts.finite_toSet
  have hx_mem : ∀ k ≤ N, x k ∈ W := fun k hk =>
    Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)))
  have qk : ∀ k ≤ N, z k ∈ W := fun k hk =>
    Submodule.subset_span (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩)))
  have q2 : q1 ∈ W := Submodule.subset_span (Finset.mem_insert_self _ _)
  let FW : W → ℝ := fun w => F w.val
  have hFW : ConvexOn ℝ Set.univ FW := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
    exact hF.2 (Set.mem_univ u.val) (Set.mem_univ v.val) ha hb hab
  have hminW : ∀ w : W, FW ⟨q1, q2⟩ ≤ FW w := fun w => qb w.val
  -- Choose prox_W(w) for every w : W
  choose zW hzW using fun w : W => exists_prox_finiteDim hFW hminW hlam w
  let G : W → ℝ := fun w => q3 * FW (zW w) + (1 / 2) * ‖w - zW w‖ ^ 2
  let g : W → W := fun w => w - zW w
  have q6 : IsSmoothConvex G g :=
    isSmoothConvex_of_Q (fun u v => moreau_Q hFW hlam (hzW v))
  have hxsW : (⟨q1, q2⟩ : W) = zW ⟨q1, q2⟩ := by
    have hpxs : IsProx FW q3 ⟨q1, q2⟩ ⟨q1, q2⟩ := by
      intro w
      have h1 := hminW w
      have hnn : 0 ≤ (1 / (2 * q3)) * ‖w - ⟨q1, q2⟩‖ ^ 2 := by positivity
      simp only [sub_self, norm_zero, sq, mul_zero, add_zero]
      linarith
    exact prox_unique hFW hlam hpxs (hzW ⟨q1, q2⟩)
  have hmin_phi : ∀ w : W, G ⟨q1, q2⟩ ≤ G w := by
    intro w
    dsimp only [G]
    rw [← hxsW]
    simp only [sub_self, norm_zero, sq, mul_zero, add_zero]
    have h1 := hminW (zW w)
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖w - zW w‖ ^ 2 := by positivity
    nlinarith
  -- Trajectory inside W
  let Y : ℕ → W := fun k => if hk : k ≤ N then ⟨x k, hx_mem k hk⟩ else 0
  have hzW_eq : ∀ k (hk : k ≤ N), zW (Y k) = ⟨z k, qk k hk⟩ := by
    intro k hk
    have hpk : IsProx FW q3 (Y k) ⟨z k, qk k hk⟩ := by
      intro w
      have hsub1 : ‖(⟨z k, qk k hk⟩ : W) - Y k‖ = ‖z k - x k‖ := by
        simp only [Y, dif_pos hk]; rfl
      have hsub2 : ‖w - Y k‖ = ‖w.val - x k‖ := by
        simp only [Y, dif_pos hk]; rfl
      rw [hsub1, hsub2]
      exact ql.1 k hk w.val
    exact prox_unique hFW hlam (hzW (Y k)) hpk
  have hgd : IsGDTrajectory g h Y := by
    intro k hk
    have hkN : k ≤ N := le_of_lt hk
    have hk1N : k + 1 ≤ N := hk
    have hzk : zW (Y k) = ⟨z k, qk k hkN⟩ := hzW_eq k hkN
    ext
    dsimp only [g]
    rw [hzk]
    simp only [Y, dif_pos hkN, dif_pos hk1N]
    change x (k + 1) = x k - h[k] • (x k - z k)
    rw [ql.2 k hk]
    rw [← neg_sub (z k) (x k), smul_neg, sub_neg_eq_add]
  have hpot := hs.2.2.2 W G g ⟨q1, q2⟩ Y q6 hmin_phi hgd
  -- Extract the proximal bound from hpot!
  have hS_nn : 0 ≤ h.sum := List.sum_nonneg (fun s hs' => le_of_lt (hs.1 s hs'))
  have h1S_pos : 0 < 1 + h.sum := by linarith
  have q9 : q4 = (1 + h.sum)⁻¹ := hs.2.1
  have heta_pos : 0 < q4 := by rw [q9]; positivity
  have heta_le1 : q4 ≤ 1 := by
    rw [q9]; exact inv_le_one_of_one_le₀ (by linarith)
  set S : ℝ := h.sum
  have hS_eta : S = (1 - q4) / q4 := by
    rw [q9]; field_simp; ring
  have hS1_eta : S + 1 = q4⁻¹ := by
    rw [q9, inv_inv]; ring
  set Z : W := Y N - ⟨z N, qk N (le_refl N)⟩
  set R : ℝ := ‖x 0 - q1‖
  set q5 : ℝ := F (z N) - F q1
  have hgN : g (Y N) = Z := by
    simp only [g, Z, hzW_eq N (le_refl N)]
  have hphiN : G (Y N) - G ⟨q1, q2⟩ = q3 * q5 + (1 / 2) * ‖Z‖ ^ 2 := by
    dsimp only [G]
    rw [hzW_eq N (le_refl N), ← hxsW]
    simp only [sub_self, norm_zero, sq, mul_zero, add_zero, FW, q5, Z, Y, dif_pos (le_refl N)]
    ring
  have hx0_norm : ‖Y 0 - ⟨q1, q2⟩‖ = R := by
    simp only [Y, dif_pos (Nat.zero_le N), R]
    rfl
  rw [hgN, hphiN, hx0_norm] at hpot
  -- Multiply hpot by 2 / q4^2
  have qh :
      ‖Y N - ⟨q1, q2⟩‖ ^ 2 + S * (S + 2) * ‖Z‖ ^ 2 + 2 * S * q3 * q5 ≤ R ^ 2 := by
    have qf := mul_le_mul_of_nonneg_left hpot (show 0 ≤ 2 / q4 ^ 2 by positivity)
    have h1 : (2 / q4 ^ 2) * ((1 - q4) / 2) = S * (S + 1) := by
      rw [hS_eta]; field_simp; ring
    have h2 : (2 / q4 ^ 2) * (q4 ^ 2 / 2) = 1 := by field_simp
    have h3 : (2 / q4 ^ 2) * (q4 * (1 - q4)) = 2 * S := by
      rw [hS_eta]; field_simp
    have hlhs :
        (2 / q4 ^ 2) * (((1 - q4) / 2) * ‖Z‖ ^ 2 + (q4 ^ 2 / 2) * ‖Y N - ⟨q1, q2⟩‖ ^ 2 +
          q4 * (1 - q4) * (q3 * q5 + 1 / 2 * ‖Z‖ ^ 2)) =
        ‖Y N - ⟨q1, q2⟩‖ ^ 2 + S * (S + 2) * ‖Z‖ ^ 2 + 2 * S * q3 * q5 := by
      calc (2 / q4 ^ 2) * (((1 - q4) / 2) * ‖Z‖ ^ 2 +
              (q4 ^ 2 / 2) * ‖Y N - ⟨q1, q2⟩‖ ^ 2 +
              q4 * (1 - q4) * (q3 * q5 + 1 / 2 * ‖Z‖ ^ 2))
          = ((2 / q4 ^ 2) * ((1 - q4) / 2)) * ‖Z‖ ^ 2 +
            ((2 / q4 ^ 2) * (q4 ^ 2 / 2)) * ‖Y N - ⟨q1, q2⟩‖ ^ 2 +
            ((2 / q4 ^ 2) * (q4 * (1 - q4))) * (q3 * q5 + 1 / 2 * ‖Z‖ ^ 2) := by ring
        _ = (S * (S + 1)) * ‖Z‖ ^ 2 + 1 * ‖Y N - ⟨q1, q2⟩‖ ^ 2 +
            (2 * S) * (q3 * q5 + 1 / 2 * ‖Z‖ ^ 2) := by rw [h1, h2, h3]
        _ = ‖Y N - ⟨q1, q2⟩‖ ^ 2 + S * (S + 2) * ‖Z‖ ^ 2 + 2 * S * q3 * q5 := by ring
    have hrhs : (2 / q4 ^ 2) * ((q4 ^ 2 / 2) * R ^ 2) = R ^ 2 := by field_simp
    linarith
  -- Subgradient inequality: ⟪Z, zN - x*⟫ ≥ q3 * q5
  have hsg := prox_subgrad hF hlam (ql.1 N (le_refl N)) q1
  have hsgW : q3 * q5 ≤ inner ℝ Z (⟨z N, qk N (le_refl N)⟩ - ⟨q1, q2⟩) := by
    have hneg : inner ℝ (x N - z N) (q1 - z N) = -inner ℝ (x N - z N) (z N - q1) := by
      rw [← inner_neg_right, neg_sub]
    have hinner_eq : inner ℝ Z (⟨z N, qk N (le_refl N)⟩ - ⟨q1, q2⟩) =
        inner ℝ (x N - z N) (z N - q1) := by
      simp only [Z, Y, dif_pos (le_refl N)]; rfl
    rw [hinner_eq]
    dsimp only [q5]
    linarith
  -- Algebraic completion of the square without dividing by ‖Z‖!
  -- Multiply qh by ‖Z‖^2 and use Cauchy-Schwarz:
  -- ‖Y N - x*‖^2 * ‖Z‖^2 ≥ ⟪Z, Y N - x*⟫^2 = (⟪Z, zN - x*⟫ + ‖Z‖^2)^2 ≥ (q3 * q5 + ‖Z‖^2)^2!
  have hDelta_nn : 0 ≤ q5 := by dsimp only [q5]; linarith [qb (z N)]
  have hCS : (q3 * q5 + ‖Z‖ ^ 2) ^ 2 ≤ ‖Y N - ⟨q1, q2⟩‖ ^ 2 * ‖Z‖ ^ 2 := by
    have hdecomp : Y N - ⟨q1, q2⟩ = (⟨z N, qk N (le_refl N)⟩ - ⟨q1, q2⟩) + Z := by
      dsimp only [Z]; abel
    have hge : q3 * q5 + ‖Z‖ ^ 2 ≤ inner ℝ Z (Y N - ⟨q1, q2⟩) := by
      rw [hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
      linarith
    have hcs1 := real_inner_le_norm Z (Y N - ⟨q1, q2⟩)
    have hnn : 0 ≤ q3 * q5 + ‖Z‖ ^ 2 := by positivity
    have hsq := pow_le_pow_left₀ hnn (hge.trans hcs1) 2
    nlinarith [norm_nonneg Z, norm_nonneg (Y N - ⟨q1, q2⟩)]
  -- Now: (q3 * q5 + (S + 1) * ‖Z‖^2)^2 ≤ R^2 * ‖Z‖^2!
  -- Wait: check that identity!
  -- (q3 * q5 + (S + 1) * ‖Z‖^2)^2 = (q3 * q5 + ‖Z‖^2)^2 + 2 * S * q3 * q5 * ‖Z‖^2 + S * (S + 2) * ‖Z‖^4
  -- ≤ (‖Y N - x*‖^2 + 2 * S * q3 * q5 + S * (S + 2) * ‖Z‖^2) * ‖Z‖^2 ≤ R^2 * ‖Z‖^2!!
  have hkey : (q3 * q5 + (S + 1) * ‖Z‖ ^ 2) ^ 2 ≤ (R * ‖Z‖) ^ 2 := by
    have hexp : (q3 * q5 + (S + 1) * ‖Z‖ ^ 2) ^ 2 =
        (q3 * q5 + ‖Z‖ ^ 2) ^ 2 +
        (2 * S * q3 * q5 + S * (S + 2) * ‖Z‖ ^ 2) * ‖Z‖ ^ 2 := by ring
    have qf := mul_le_mul_of_nonneg_right qh (sq_nonneg ‖Z‖)
    have hrhs : R ^ 2 * ‖Z‖ ^ 2 = (R * ‖Z‖) ^ 2 := by ring
    linarith
  have hlin : q3 * q5 + (S + 1) * ‖Z‖ ^ 2 ≤ R * ‖Z‖ := by
    have h1 : 0 ≤ q3 * q5 + (S + 1) * ‖Z‖ ^ 2 := by positivity
    have h2 : 0 ≤ R * ‖Z‖ := by positivity
    nlinarith only [hkey, h1, h2]
  -- By AM-GM / square: 4 * (S + 1) * (q3 * q5) ≤ R^2!
  have hamgm : 4 * (S + 1) * (q3 * q5) ≤ R ^ 2 := by
    have hS1_pos : 0 < S + 1 := by linarith only [h1S_pos]
    have hmul4 : 4 * (S + 1) * (q3 * q5 + (S + 1) * ‖Z‖ ^ 2) ≤ 4 * (S + 1) * (R * ‖Z‖) :=
      mul_le_mul_of_nonneg_left hlin (by linarith only [hS1_pos])
    nlinarith only [hmul4, sq_nonneg (2 * (S + 1) * ‖Z‖ - R)]
  -- Divide by 4 * q3 * (S + 1) = 4 * q3 / q4
  have hfinal : q5 ≤ q4 * R ^ 2 / (4 * q3) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * q3)]
    have qf : (S + 1) * (q5 * (4 * q3)) ≤ (S + 1) * (q4 * R ^ 2) := by
      have hS1e : (S + 1) * q4 = 1 := by rw [hS1_eta, inv_mul_cancel₀ (ne_of_gt heta_pos)]
      calc (S + 1) * (q5 * (4 * q3)) = 4 * (S + 1) * (q3 * q5) := by ring
        _ ≤ R ^ 2 := hamgm
        _ = ((S + 1) * q4) * R ^ 2 := by rw [hS1e, one_mul]
        _ = (S + 1) * (q4 * R ^ 2) := by ring
    exact le_of_mul_le_mul_left qf (by linarith)
  exact hfinal

/-- Theorem 1 (tightness): explicit 1D instance `F(t) = a |t|` attaining exact equality. -/
private lemma theorem1_tight {h : List ℝ} {q4 q3 R : ℝ}
    (hs : IsSComposable h q4) (hlam : 0 < q3) (hR : 0 < R) :
    ∃ (F : ℝ → ℝ) (q1 : ℝ) (x z : ℕ → ℝ),
      ConvexOn ℝ Set.univ F ∧
      (∀ y : ℝ, F q1 ≤ F y) ∧
      IsProxTrajectory F q3 h x z ∧
      ‖x 0 - q1‖ = R ∧
      F (z h.length) - F q1 = q4 * R ^ 2 / (4 * q3) := by
  have hS_nn : 0 ≤ h.sum := List.sum_nonneg (fun s hs' => le_of_lt (hs.1 s hs'))
  have h1S_pos : 0 < 1 + h.sum := by linarith
  have q9 : q4 = (1 + h.sum)⁻¹ := hs.2.1
  have heta_pos : 0 < q4 := by rw [q9]; positivity
  set S : ℝ := h.sum
  set a : ℝ := R / (2 * q3 * (S + 1))
  have ha_pos : 0 < a := by positivity
  let F : ℝ → ℝ := fun t => a * |t|
  let T : ℕ → ℝ := fun k => (h.take k).sum
  let x : ℕ → ℝ := fun k => R - q3 * a * T k
  let z : ℕ → ℝ := fun k => x k - q3 * a
  have qd : ConvexOn ℝ Set.univ F := by
    refine ⟨convex_univ, fun u _ v _ c d hc hd _ => ?_⟩
    dsimp only [F]; simp only [smul_eq_mul]
    have htri : |c * u + d * v| ≤ c * |u| + d * |v| := by
      calc |c * u + d * v| ≤ |c * u| + |d * v| := abs_add_le _ _
        _ = |c| * |u| + |d| * |v| := by rw [abs_mul, abs_mul]
        _ = c * |u| + d * |v| := by rw [abs_of_nonneg hc, abs_of_nonneg hd]
    nlinarith
  have qb : ∀ y : ℝ, F 0 ≤ F y := by
    intro y; dsimp only [F]; simp only [abs_zero, mul_zero]; positivity
  have hT_le : ∀ k : ℕ, T k ≤ S := by
    intro k
    dsimp only [T, S]
    have hsplit : h = h.take k ++ h.drop k := (List.take_append_drop k h).symm
    have hsum : h.sum = (h.take k).sum + (h.drop k).sum := by
      conv_lhs => rw [hsplit]
      exact List.sum_append
    have hdrop_nn : 0 ≤ (h.drop k).sum :=
      List.sum_nonneg (fun s hs' => le_of_lt (hs.1 s (List.mem_of_mem_drop hs')))
    linarith
  have hz_pos : ∀ k : ℕ, 0 ≤ z k := by
    intro k
    dsimp only [z, x]
    have hTk := hT_le k
    have hprod : q3 * a * (S + 1) = R / 2 := by
      dsimp only [a]; field_simp
    have hle : q3 * a * (T k + 1) ≤ q3 * a * (S + 1) := by nlinarith
    linarith
  have hprox : ∀ k : ℕ, k ≤ h.length → IsProx F q3 (x k) (z k) := by
    intro k _ y
    dsimp only [F]
    have hzk := hz_pos k
    rw [abs_of_nonneg hzk]
    have hy : y ≤ |y| := le_abs_self y
    have hnorm1 : ‖z k - x k‖ ^ 2 = (q3 * a) ^ 2 := by
      dsimp only [z]; simp [Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm2 : ‖y - x k‖ ^ 2 = (y - x k) ^ 2 := by simp [Real.norm_eq_abs]
    rw [hnorm1, hnorm2]
    have h2lam : 0 < 2 * q3 := by positivity
    -- Goal: a * (x k - q3 * a) + 1/(2*q3) * (q3 * a)^2 ≤ a * |y| + 1/(2*q3) * (y - x k)^2
    have hsq : 0 ≤ (y - (x k - q3 * a)) ^ 2 := sq_nonneg _
    have hid : a * (x k - q3 * a) + (1 / (2 * q3)) * (q3 * a) ^ 2 +
        (1 / (2 * q3)) * (y - (x k - q3 * a)) ^ 2 =
        a * y + (1 / (2 * q3)) * (y - x k) ^ 2 := by
      field_simp; ring
    have hge : a * y ≤ a * |y| := by nlinarith
    dsimp only [z]
    nlinarith [mul_nonneg (show 0 ≤ 1 / (2 * q3) by positivity) hsq]
  have qc : ∀ (k : ℕ) (hk : k < h.length), x (k + 1) = x k + h[k] • (z k - x k) := by
    intro k hk
    dsimp only [x, z, T]
    rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.sum_append,
      List.sum_singleton]
    simp only [smul_eq_mul]
    ring
  have hx0 : ‖x 0 - 0‖ = R := by
    dsimp only [x, T]; simp [Real.norm_eq_abs, abs_of_pos hR]
  have hval : F (z h.length) - F 0 = q4 * R ^ 2 / (4 * q3) := by
    dsimp only [F, z, x, T]
    rw [List.take_length]
    have hprod : q3 * a * (S + 1) = R / 2 := by
      dsimp only [a]; field_simp
    have hzN : R - q3 * a * S - q3 * a = R / 2 := by linarith
    change a * |R - q3 * a * S - q3 * a| - a * |0| = _
    rw [hzN, abs_of_pos (by positivity : 0 < R / 2), abs_zero, mul_zero, sub_zero]
    rw [q9]
    dsimp only [a, S]
    field_simp
    ring
  exact ⟨F, 0, x, z, qd, qb, ⟨hprox, qc⟩, hx0, hval⟩

/-! ### Part 3: Self-contained proof that `silverSchedule m` is `s`-composable -/

private lemma silverRatio_pos : 0 < silverRatio := by
  unfold silverRatio; positivity

private lemma silverRatio_sq : silverRatio ^ 2 = 2 * silverRatio + 1 := by
  unfold silverRatio
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma silverRatio_mul_conj : silverRatio * (Real.sqrt 2 - 1) = 1 := by
  unfold silverRatio
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma silverSchedule_len (m : ℕ) : (silverSchedule m).length = 2 ^ m - 1 := by
  induction m with
  | zero => simp [silverSchedule]
  | succ m ih =>
    simp only [silverSchedule, List.length_append, List.length_singleton, ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma silverSchedule_pos (m : ℕ) : ∀ s ∈ silverSchedule m, 0 < s := by
  induction m with
  | zero => intro s hs; simp [silverSchedule] at hs
  | succ m ih =>
    intro s hs
    simp only [silverSchedule, List.mem_append, List.mem_singleton] at hs
    rcases hs with (hs | rfl) | hs
    · exact ih s hs
    · have h1 : 0 < Real.sqrt 2 - 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have h2 : 0 < silverRatio ^ m := pow_pos silverRatio_pos m
      nlinarith
    · exact ih s hs

private lemma silverSchedule_sum (m : ℕ) : 1 + (silverSchedule m).sum = silverRatio ^ m := by
  induction m with
  | zero => simp [silverSchedule]
  | succ m ih =>
    simp only [silverSchedule, List.sum_append, List.sum_singleton]
    have qf : silverRatio ^ m * (Real.sqrt 2 - 1) * silverRatio = silverRatio ^ m := by
      calc silverRatio ^ m * (Real.sqrt 2 - 1) * silverRatio
          = silverRatio ^ m * (silverRatio * (Real.sqrt 2 - 1)) := by ring
        _ = silverRatio ^ m := by rw [silverRatio_mul_conj, mul_one]
    have qc : 2 * silverRatio ^ m + silverRatio ^ m * (Real.sqrt 2 - 1) =
        silverRatio ^ (m + 1) := by
      have h1 : (2 * silverRatio ^ m + silverRatio ^ m * (Real.sqrt 2 - 1)) * silverRatio =
          silverRatio ^ (m + 1) * silverRatio := by
        calc (2 * silverRatio ^ m + silverRatio ^ m * (Real.sqrt 2 - 1)) * silverRatio
            = 2 * silverRatio ^ m * silverRatio +
                silverRatio ^ m * (Real.sqrt 2 - 1) * silverRatio := by ring
          _ = 2 * silverRatio ^ m * silverRatio + silverRatio ^ m := by rw [qf]
          _ = silverRatio ^ m * (2 * silverRatio + 1) := by ring
          _ = silverRatio ^ m * silverRatio ^ 2 := by rw [silverRatio_sq]
          _ = silverRatio ^ (m + 1) * silverRatio := by ring
      exact mul_right_cancel₀ (ne_of_gt silverRatio_pos) h1
    linarith

private lemma silverSchedule_prod (m : ℕ) :
    ((silverSchedule m).map (fun s => s - 1)).prod = (silverRatio ^ m)⁻¹ := by
  induction m with
  | zero => simp [silverSchedule]
  | succ m ih =>
    simp only [silverSchedule, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one, ih]
    have qe : 1 + silverRatio ^ m * (Real.sqrt 2 - 1) - 1 =
        silverRatio ^ m * (Real.sqrt 2 - 1) := by ring
    rw [qe]
    have hne : silverRatio ^ m ≠ 0 := pow_ne_zero m (ne_of_gt silverRatio_pos)
    have hconj : Real.sqrt 2 - 1 = silverRatio⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      exact silverRatio_mul_conj
    rw [hconj, pow_succ, mul_inv]
    field_simp

/-- The history functional `H(h, η; f, g, x)` from Proposition 6 of Grimmer–Shu–Wang (2025)
/ Lemma 2 of arXiv:2609.13765. -/
private noncomputable def histExpr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : List ℝ) (q4 : ℝ) (f : E → ℝ) (g : E → E) (x : ℕ → E) : ℝ :=
  (∑ i : Fin h.length, h[i.val] *
    (2 * (f (x i.val) - f (x h.length)) + ‖g (x i.val)‖ ^ 2 +
      2 * inner ℝ (g (x i.val)) (x 0 - x i.val))) -
  ‖x h.length - x 0‖ ^ 2 - ((1 - q4) / q4 ^ 2) * ‖g (x h.length)‖ ^ 2

private lemma gd_telescope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : E → E} {h : List ℝ} {x : ℕ → E} (hgd : IsGDTrajectory g h x) :
    x 0 - x h.length = ∑ i : Fin h.length, h[i.val] • g (x i.val) := by
  have hgen : ∀ k ≤ h.length, x 0 - x k =
      ∑ i ∈ Finset.range k, (h.getD i 0) • g (x i) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have hlt : k < h.length := by omega
      have qi : h.getD k 0 = h[k] := by simp [List.getD_eq_getElem?_getD, hlt]
      rw [qi, hgd k hlt]
      abel
  rw [hgen h.length (le_refl _), ← Fin.sum_univ_eq_sum_range (fun i => (h.getD i 0) • g (x i)) h.length]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [List.getD_eq_getElem?_getD, i.isLt]

private lemma histExpr_implies_potential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : List ℝ} {q4 : ℝ} {f : E → ℝ} {g : E → E} {q1 : E} {x : ℕ → E}
    (qj : ∀ s ∈ h, 0 < s) (q9 : q4 = (1 + h.sum)⁻¹)
    (q6 : IsSmoothConvex f g) (qb : ∀ y : E, f q1 ≤ f y)
    (hgd : IsGDTrajectory g h x) (hhist : 0 ≤ histExpr h q4 f g x) :
    ((1 - q4) / 2) * ‖g (x h.length)‖ ^ 2 +
      (q4 ^ 2 / 2) * ‖x h.length - q1‖ ^ 2 +
      q4 * (1 - q4) * (f (x h.length) - f q1) ≤
      (q4 ^ 2 / 2) * ‖x 0 - q1‖ ^ 2 := by
  -- Lemma 2 of arXiv:2609.13765: add ∑ h_i Q_{*, i} ≥ 0 to histExpr!
  have hgstar : g q1 = 0 := by
    have h1 := smooth_convex_subgrad q6 (q1 - g q1) q1
    have h2 := qb (q1 - g q1)
    have h3 : q1 - g q1 - q1 = -g q1 := by abel
    -- Better: use smooth_descent at q1 with z = q1 - g q1!
    have hd := smooth_descent q6 q1 (q1 - g q1)
    rw [h3, inner_neg_right, norm_neg, real_inner_self_eq_norm_sq] at hd
    have h0 : ‖g q1‖ ^ 2 ≤ 0 := by linarith
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (g q1)])
  have hQ_sum : 0 ≤ ∑ i : Fin h.length, h[i.val] *
      (2 * (f q1 - f (x i.val)) - 2 * inner ℝ (g (x i.val)) (q1 - x i.val) -
        ‖g (x i.val)‖ ^ 2) := by
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hi_pos : 0 < h[i.val] := qj h[i.val] (List.getElem_mem i.isLt)
    have hQ := smooth_convex_Q q6 q1 (x i.val)
    rw [hgstar, zero_sub, norm_neg] at hQ
    exact mul_nonneg (le_of_lt hi_pos) hQ
  have hsum_h : (∑ i : Fin h.length, h[i.val]) = (1 - q4) / q4 := by
    have h1 : (∑ i : Fin h.length, h[i.val]) = h.sum := by
      rw [← List.sum_ofFn]
      congr 1
      exact List.ofFn_getElem
    have hSn : 0 ≤ h.sum := List.sum_nonneg (fun s hs' => le_of_lt (qj s hs'))
    have h1S : 0 < 1 + h.sum := by linarith
    rw [h1, q9]; field_simp; ring
  have htel := gd_telescope hgd
  have hcombine :
      histExpr h q4 f g x +
      (∑ i : Fin h.length, h[i.val] *
        (2 * (f q1 - f (x i.val)) - 2 * inner ℝ (g (x i.val)) (q1 - x i.val) -
          ‖g (x i.val)‖ ^ 2)) =
      (2 * (1 - q4) / q4) * (f q1 - f (x h.length)) +
      ‖x 0 - q1‖ ^ 2 - ‖x h.length - q1‖ ^ 2 -
      ((1 - q4) / q4 ^ 2) * ‖g (x h.length)‖ ^ 2 := by
    unfold histExpr
    have hinner_add :
        (∑ i : Fin h.length, h[i.val] *
          (2 * (f (x i.val) - f (x h.length)) + ‖g (x i.val)‖ ^ 2 +
            2 * inner ℝ (g (x i.val)) (x 0 - x i.val))) +
        (∑ i : Fin h.length, h[i.val] *
          (2 * (f q1 - f (x i.val)) - 2 * inner ℝ (g (x i.val)) (q1 - x i.val) -
            ‖g (x i.val)‖ ^ 2)) =
        (∑ i : Fin h.length, h[i.val] * (2 * (f q1 - f (x h.length)))) +
        2 * inner ℝ (∑ i : Fin h.length, h[i.val] • g (x i.val)) (x 0 - q1) := by
      rw [← Finset.sum_add_distrib, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [inner_smul_left]
      simp only [conj_trivial]
      have hinner_id : inner ℝ (g (x i.val)) (x 0 - q1) =
          inner ℝ (g (x i.val)) (x 0 - x i.val) - inner ℝ (g (x i.val)) (q1 - x i.val) := by
        rw [← inner_sub_right]; congr 1; abel
      rw [hinner_id]
      ring
    rw [← htel] at hinner_add
    have hconst : (∑ i : Fin h.length, h[i.val] * (2 * (f q1 - f (x h.length)))) =
        (2 * (1 - q4) / q4) * (f q1 - f (x h.length)) := by
      rw [← Finset.sum_mul, hsum_h]; ring
    have hnorm_id : 2 * inner ℝ (x 0 - x h.length) (x 0 - q1) - ‖x h.length - x 0‖ ^ 2 =
        ‖x 0 - q1‖ ^ 2 - ‖x h.length - q1‖ ^ 2 := by
      set u : E := x 0 - q1
      set v : E := x 0 - x h.length
      have h1 : x h.length - q1 = u - v := by dsimp only [u, v]; abel
      have h2 : x h.length - x 0 = -v := by dsimp only [v]; abel
      rw [h1, h2, norm_neg, norm_sub_sq_real u v, real_inner_comm v u]
      ring
    linarith
  have htot : 0 ≤ (2 * (1 - q4) / q4) * (f q1 - f (x h.length)) +
      ‖x 0 - q1‖ ^ 2 - ‖x h.length - q1‖ ^ 2 -
      ((1 - q4) / q4 ^ 2) * ‖g (x h.length)‖ ^ 2 := by linarith
  have hSn : 0 ≤ h.sum := List.sum_nonneg (fun s hs' => le_of_lt (qj s hs'))
  have heta_pos : 0 < q4 := by rw [q9]; positivity
  have qf := mul_le_mul_of_nonneg_left htot (show 0 ≤ q4 ^ 2 / 2 by positivity)
  have h1 : (q4 ^ 2 / 2) * (2 * (1 - q4) / q4) = q4 * (1 - q4) := by field_simp
  have h2 : (q4 ^ 2 / 2) * ((1 - q4) / q4 ^ 2) = (1 - q4) / 2 := by field_simp
  have hdist : (q4 ^ 2 / 2) * ((2 * (1 - q4) / q4) * (f q1 - f (x h.length)) +
      ‖x 0 - q1‖ ^ 2 - ‖x h.length - q1‖ ^ 2 -
      ((1 - q4) / q4 ^ 2) * ‖g (x h.length)‖ ^ 2) =
      q4 * (1 - q4) * (f q1 - f (x h.length)) +
      (q4 ^ 2 / 2) * ‖x 0 - q1‖ ^ 2 - (q4 ^ 2 / 2) * ‖x h.length - q1‖ ^ 2 -
      ((1 - q4) / 2) * ‖g (x h.length)‖ ^ 2 := by
    calc _ = ((q4 ^ 2 / 2) * (2 * (1 - q4) / q4)) * (f q1 - f (x h.length)) +
             (q4 ^ 2 / 2) * ‖x 0 - q1‖ ^ 2 - (q4 ^ 2 / 2) * ‖x h.length - q1‖ ^ 2 -
             ((q4 ^ 2 / 2) * ((1 - q4) / q4 ^ 2)) * ‖g (x h.length)‖ ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  linarith

private lemma silver_alg_identity (a q8 fx fy n0 n1s n2 n3 i01 i02 i03 i12 i13 i23 s1 s2 : ℝ)
    (ha : a ≠ 0) (hrho : q8 ≠ 0) (hrho_sq : q8 ^ 2 = 2 * q8 + 1) :
    s1 + (1 + (a * q8)⁻¹) * (2 * (fx - fy) + n1s - 2 * i01) + s2 - n2 -
      (1 - a * q8⁻¹) / (a * q8⁻¹) ^ 2 * n3 =
    s1 + 2 * (1 - a) / a * (fy - fx) - n0 - (1 - a) / a ^ 2 * n1s +
      (1 + 2 * q8) *
        (s2 + (n0 - 2 * (1 + (a * q8)⁻¹) * i01 + (1 + (a * q8)⁻¹) ^ 2 * n1s) - n2 -
          (1 - a) / a ^ 2 * n3) +
      q8 *
        (-2 * s2 + 2 * (1 - a) / a * (fx - fy) -
          2 * (n0 - (1 + (a * q8)⁻¹) * i01 - i02) -
          2 * (i02 - (1 + (a * q8)⁻¹) * i12 - n2) - (1 - a) / a * n1s +
          2 * (i01 - (1 + (a * q8)⁻¹) * n1s - i12) - (1 - a) / a * n3 +
          2 * (i03 - (1 + (a * q8)⁻¹) * i13 - i23)) +
      q8 *
        (2 * (1 + (a * q8)⁻¹ - 2) * (fy - fx) - 2 * (i03 - i23) - (n1s - 2 * i13 + n3) +
          (1 + (a * q8)⁻¹ - 1) * (-2 * (i12 - i01) - (n1s - 2 * i13 + n3))) := by
  have hpoly : q8 ^ 2 - 2 * q8 - 1 = 0 := by linarith
  field_simp
  linear_combination
    (-2 * a * q8 * (fx - fy) + (a * q8 + 1) * n1s - q8 ^ 2 * n3) * hpoly

/-- Symmetric `s`-join induction step for the silver schedule (`σ = ρ = 1 + √2`):
exact zero-remainder identity! -/
private lemma silver_histExpr_nonneg (m : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (f : E → ℝ) (g : E → E) (x : ℕ → E),
      IsSmoothConvex f g →
      IsGDTrajectory g (silverSchedule m) x →
      0 ≤ histExpr (silverSchedule m) (silverRatio ^ m)⁻¹ f g x := by
  induction m with
  | zero =>
    intro E _ _ f g x _ _
    simp [histExpr, silverSchedule]
    exact le_refl 0
  | succ m ih =>
    intro E _ _ f g x q6 hgd
    set h1 : List ℝ := silverSchedule m
    set a : ℝ := (silverRatio ^ m)⁻¹
    set q8 : ℝ := silverRatio
    set q7 : ℝ := 1 + silverRatio ^ m * (Real.sqrt 2 - 1)
    set q4 : ℝ := (silverRatio ^ (m + 1))⁻¹
    set q : ℕ := h1.length
    set h : List ℝ := h1 ++ [q7] ++ h1
    change IsGDTrajectory g h x at hgd
    change 0 ≤ histExpr h q4 f g x
    have hlen : h.length = 2 * q + 1 := by
      simp only [h, q, List.length_append, List.length_singleton]; omega
    have ha_pos : 0 < a := inv_pos.mpr (pow_pos silverRatio_pos m)
    have qo : 0 < q8 := silverRatio_pos
    have hconj : Real.sqrt 2 - 1 = q8⁻¹ := by
      apply eq_inv_of_mul_eq_one_right; exact silverRatio_mul_conj
    have hmu_eq : q7 = 1 + (a * q8)⁻¹ := by
      dsimp only [q7, a, q8]
      rw [hconj]
      have h1' : silverRatio ^ m ≠ 0 := pow_ne_zero m (ne_of_gt silverRatio_pos)
      have h2' : silverRatio ≠ 0 := ne_of_gt silverRatio_pos
      change 1 + silverRatio ^ m * silverRatio⁻¹ = 1 + ((silverRatio ^ m)⁻¹ * silverRatio)⁻¹
      field_simp
    have q9 : q4 = a * q8⁻¹ := by
      dsimp only [q4, a, q8]; rw [pow_succ, mul_inv]
    have hrho_sq : q8 ^ 2 = 2 * q8 + 1 := silverRatio_sq
    have hsum1 : (∑ i : Fin q, h1[i.val]) = (1 - a) / a := by
      have h1s : (∑ i : Fin q, h1[i.val]) = h1.sum := by
        rw [← List.sum_ofFn]; congr 1; exact List.ofFn_getElem
      have hs := silverSchedule_sum m
      have hne : silverRatio ^ m ≠ 0 := pow_ne_zero m (ne_of_gt silverRatio_pos)
      have hratio : (1 - a) / a = silverRatio ^ m - 1 := by
        dsimp only [a]; field_simp
      rw [h1s, hratio]; dsimp only [h1]; linarith
    -- Sub-trajectories: first qr x_0..x_{q}, middle step x_{q+1} = x_{q} - q7 * g(x_{q}),
    -- second qr y_k = x_{q + 1 + k} for k = 0..n1
    have hgd1 : IsGDTrajectory g h1 x := by
      intro k hk
      have hk' : k < h.length := by rw [hlen]; omega
      have qi : h[k]'hk' = h1[k]'hk := by
        simp only [h, List.append_assoc]
        rw [List.getElem_append_left hk]
      simpa only [qi] using hgd k hk'
    have hmid : x (q + 1) = x q - q7 • g (x q) := by
      have hk' : q < h.length := by rw [hlen]; omega
      have qi : h[q]'hk' = q7 := by
        simp only [h, List.append_assoc]
        rw [List.getElem_append_right (le_refl q)]
        simp [q]
      simpa only [qi] using hgd q hk'
    let y : ℕ → E := fun k => x (q + 1 + k)
    have hgd2 : IsGDTrajectory g h1 y := by
      intro k hk
      have hk' : q + 1 + k < h.length := by rw [hlen]; omega
      have qi : h[q + 1 + k]'hk' = h1[k]'hk := by
        simp only [h, List.append_assoc]
        rw [List.getElem_append_right (by omega : h1.length ≤ q + 1 + k)]
        have qe : q + 1 + k - h1.length = k + 1 := by dsimp [q]; omega
        simp only [qe, List.cons_append, List.nil_append, List.getElem_cons_succ]
      have qc := hgd (q + 1 + k) hk'
      rw [qi] at qc
      simpa only [y, Nat.add_assoc] using qc
    -- Nonnegative ingredients:
    have hP1 : 0 ≤ histExpr h1 a f g x := ih f g x q6 hgd1
    have hP2 : 0 ≤ histExpr h1 a f g y := ih f g y q6 hgd2
    have hP3 : 0 ≤ ∑ i : Fin q, h1[i.val] *
        ((2 * (f (x q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (x q - y i.val) -
          ‖g (x q) - g (y i.val)‖ ^ 2) +
         (2 * (f (y q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (y q - y i.val) -
          ‖g (y q) - g (y i.val)‖ ^ 2)) := by
      refine Finset.sum_nonneg (fun i _ => mul_nonneg (le_of_lt (silverSchedule_pos m _ (List.getElem_mem i.isLt)))
        (add_nonneg (smooth_convex_Q q6 (x q) (y i.val))
          (smooth_convex_Q q6 (y q) (y i.val))))
    have hmu1_nn : 0 ≤ q7 - 1 := by
      dsimp only [q7]
      have h1' : 0 < Real.sqrt 2 - 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      have h2' : 0 < silverRatio ^ m := pow_pos silverRatio_pos m
      nlinarith
    have hP4 : 0 ≤
        (2 * (f (x q) - f (y q)) - 2 * inner ℝ (g (y q)) (x q - y q) -
          ‖g (x q) - g (y q)‖ ^ 2) +
        (q7 - 1) * (2 * (f (y q) - f (x q)) - 2 * inner ℝ (g (x q)) (y q - x q) -
          ‖g (y q) - g (x q)‖ ^ 2) :=
      add_nonneg (smooth_convex_Q q6 (x q) (y q))
        (mul_nonneg hmu1_nn (smooth_convex_Q q6 (y q) (x q)))
    -- Abbreviations for the 4 vectors Δ₀, Δ₁, Δ₂, Δ₃ and the two qr sums S1, S2
    set A : E := x q - x 0
    set B : E := g (x q)
    set C : E := y q - x 0
    set D : E := g (y q)
    have hx_end : x h.length = y q := by
      dsimp only [y]; congr 1; rw [hlen]; omega
    have htel2 : y 0 - y q = ∑ i : Fin q, h1[i.val] • g (y i.val) := gd_telescope hgd2
    have hy0_eq : y 0 - x 0 = A - q7 • B := by
      dsimp only [y, A, B]; rw [Nat.add_zero, hmid]; abel
    have hSb : y 0 - y q = A - q7 • B - C := by
      have : y 0 - y q = (y 0 - x 0) - (y q - x 0) := by abel
      rw [this, hy0_eq]
    -- Split the sum in `histExpr h q4 f g x` into qr 1, middle index `q`, and qr 2
    let qa (j : ℕ) (val : ℝ) : ℝ :=
      val * (2 * (f (x j) - f (y q)) + ‖g (x j)‖ ^ 2 + 2 * inner ℝ (g (x j)) (x 0 - x j))
    have hsum_split :
        (∑ i : Fin h.length, h[i.val] *
          (2 * (f (x i.val) - f (x h.length)) + ‖g (x i.val)‖ ^ 2 +
            2 * inner ℝ (g (x i.val)) (x 0 - x i.val))) =
        (∑ i : Fin q, qa i.val h1[i.val]) +
        qa q q7 +
        (∑ i : Fin q, qa (q + 1 + i.val) h1[i.val]) := by
      simp_rw [hx_end]
      have hcast : ∀ (l1 l2 : List ℝ) (F : ℕ → ℝ → ℝ),
          (∑ i : Fin (l1 ++ l2).length, F i.val ((l1 ++ l2)[i.val])) =
          (∑ i : Fin l1.length, F i.val l1[i.val]) +
          (∑ i : Fin l2.length, F (l1.length + i.val) l2[i.val]) := by
        intro l1 l2 F
        have h1 : (∑ i : Fin (l1 ++ l2).length, F i.val ((l1 ++ l2)[i.val])) =
            ∑ i ∈ Finset.range (l1 ++ l2).length, F i ((l1 ++ l2).getD i 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        have h2 : (∑ i : Fin l1.length, F i.val l1[i.val]) =
            ∑ i ∈ Finset.range l1.length, F i (l1.getD i 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        have h3 : (∑ i : Fin l2.length, F (l1.length + i.val) l2[i.val]) =
            ∑ i ∈ Finset.range l2.length, F (l1.length + i) (l2.getD i 0) := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt, Option.getD_some]
        rw [h1, h2, h3, List.length_append, Finset.sum_range_add]
        congr 1
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hlt : j < l1.length := Finset.mem_range.mp hj
          have hlt' : j < (l1 ++ l2).length := by rw [List.length_append]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt,
            Option.getD_some, Option.getD_some, List.getElem_append_left hlt]
        · refine Finset.sum_congr rfl (fun j hj => ?_)
          have hlt : j < l2.length := Finset.mem_range.mp hj
          have hlt' : l1.length + j < (l1 ++ l2).length := by rw [List.length_append]; omega
          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt,
            Option.getD_some, Option.getD_some,
            List.getElem_append_right (Nat.le_add_right l1.length j)]
          simp only [Nat.add_sub_cancel_left]
      -- Apply hcast twice to h = (h1 ++ [q7]) ++ h1
      have h12 := hcast (h1 ++ [q7]) h1 qa
      have h1m := hcast h1 [q7] qa
      change (∑ i : Fin ((h1 ++ [q7]) ++ h1).length, qa i.val (((h1 ++ [q7]) ++ h1)[i.val])) = _
      rw [h12, h1m]
      simp only [List.length_append, List.length_singleton, Fin.sum_univ_one, Fin.val_zero,
        add_zero, List.getElem_singleton, q]
    -- Express the sums in hP1, hP2, hP3 in terms of the two qr sums S1, S2 and Δ₀..Δ₃
    set S1 : ℝ := ∑ i : Fin q, qa i.val h1[i.val]
    set S2 : ℝ := ∑ i : Fin q, qa (q + 1 + i.val) h1[i.val]
    have hP1_eq : histExpr h1 a f g x =
        S1 + (2 * (1 - a) / a) * (f (y q) - f (x q)) - ‖A‖ ^ 2 -
        ((1 - a) / a ^ 2) * ‖B‖ ^ 2 := by
      unfold histExpr
      have qp :
          (∑ i : Fin q, h1[i.val] *
            (2 * (f (x i.val) - f (x q)) + ‖g (x i.val)‖ ^ 2 +
              2 * inner ℝ (g (x i.val)) (x 0 - x i.val))) =
          S1 + (2 * (1 - a) / a) * (f (y q) - f (x q)) := by
        dsimp only [S1, qa]
        have qg : (2 * (1 - a) / a) * (f (y q) - f (x q)) =
            ∑ i : Fin q, h1[i.val] * (2 * (f (y q) - f (x q))) := by
          rw [← Finset.sum_mul, hsum1]; ring
        rw [qg, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [qp]
    have hP2_eq : histExpr h1 a f g y =
        S2 + ‖A - q7 • B‖ ^ 2 - ‖C‖ ^ 2 - ((1 - a) / a ^ 2) * ‖D‖ ^ 2 := by
      unfold histExpr
      have qp :
          (∑ i : Fin q, h1[i.val] *
            (2 * (f (y i.val) - f (y q)) + ‖g (y i.val)‖ ^ 2 +
              2 * inner ℝ (g (y i.val)) (y 0 - y i.val))) =
          S2 + 2 * inner ℝ (y 0 - y q) (y 0 - x 0) := by
        dsimp only [S2, qa, y]
        rw [htel2, sum_inner, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [inner_smul_left]; simp only [conj_trivial]
        have qe : y 0 - x (q + 1 + i.val) = (x 0 - x (q + 1 + i.val)) + (y 0 - x 0) := by abel
        rw [qe, inner_add_right]
        ring
      have qn : 2 * inner ℝ (y 0 - y q) (y 0 - x 0) - ‖y q - y 0‖ ^ 2 =
          ‖A - q7 • B‖ ^ 2 - ‖C‖ ^ 2 := by
        set u : E := y 0 - x 0
        set v : E := y 0 - y q
        have h1 : C = u - v := by dsimp only [C, u, v]; abel
        have h2 : y q - y 0 = -v := by dsimp only [v]; abel
        have hu : u = A - q7 • B := hy0_eq
        rw [h1, h2, norm_neg, norm_sub_sq_real u v, real_inner_comm v u, hu]
        ring
      linarith
    have hP3_eq :
        (∑ i : Fin q, h1[i.val] *
          ((2 * (f (x q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (x q - y i.val) -
            ‖g (x q) - g (y i.val)‖ ^ 2) +
           (2 * (f (y q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (y q - y i.val) -
            ‖g (y q) - g (y i.val)‖ ^ 2))) =
        -2 * S2 + (2 * (1 - a) / a) * (f (x q) - f (y q)) -
        2 * inner ℝ (A - q7 • B - C) A - 2 * inner ℝ (A - q7 • B - C) C -
        ((1 - a) / a) * ‖B‖ ^ 2 + 2 * inner ℝ B (A - q7 • B - C) -
        ((1 - a) / a) * ‖D‖ ^ 2 + 2 * inner ℝ D (A - q7 • B - C) := by
      -- Expand each summand cleanly!
      have hterm_eq : ∀ i : Fin q,
          h1[i.val] *
            ((2 * (f (x q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (x q - y i.val) -
              ‖g (x q) - g (y i.val)‖ ^ 2) +
             (2 * (f (y q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (y q - y i.val) -
              ‖g (y q) - g (y i.val)‖ ^ 2)) =
          -2 * qa (q + 1 + i.val) h1[i.val] +
          h1[i.val] * (2 * (f (x q) - f (y q)) - ‖B‖ ^ 2 - ‖D‖ ^ 2) +
          (-2 * inner ℝ (h1[i.val] • g (y i.val)) A -
           2 * inner ℝ (h1[i.val] • g (y i.val)) C +
           2 * inner ℝ B (h1[i.val] • g (y i.val)) +
           2 * inner ℝ D (h1[i.val] • g (y i.val))) := by
        intro i
        dsimp only [qa, y, A, B, C, D]
        rw [norm_sub_sq_real, norm_sub_sq_real]
        rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
        simp only [conj_trivial]
        have hs1 : x q - x (q + 1 + i.val) = (x q - x 0) + (x 0 - x (q + 1 + i.val)) := by abel
        have hs2 : x (q + 1 + q) - x (q + 1 + i.val) =
            (x (q + 1 + q) - x 0) + (x 0 - x (q + 1 + i.val)) := by abel
        rw [hs1, hs2, inner_add_right, inner_add_right]
        ring
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← sum_inner, ← inner_sum, ← htel2, hSb, hsum1]
      ring
    have hP4_eq :
        (2 * (f (x q) - f (y q)) - 2 * inner ℝ (g (y q)) (x q - y q) -
          ‖g (x q) - g (y q)‖ ^ 2) +
        (q7 - 1) * (2 * (f (y q) - f (x q)) - 2 * inner ℝ (g (x q)) (y q - x q) -
          ‖g (y q) - g (x q)‖ ^ 2) =
        2 * (q7 - 2) * (f (y q) - f (x q)) -
        2 * inner ℝ D (A - C) - ‖B - D‖ ^ 2 +
        (q7 - 1) * (-2 * inner ℝ B (C - A) - ‖D - B‖ ^ 2) := by
      have hs1 : x q - y q = A - C := by dsimp only [A, C]; abel
      have hs2 : y q - x q = C - A := by dsimp only [A, C]; abel
      rw [hs1, hs2]
      dsimp only [B, D]
      ring
    -- Now verify the EXACT identity:
    -- histExpr h q4 f g x = 1 * hP1 + (1 + 2 * q8) * hP2 + q8 * hP3 + q8 * hP4!!
    have hident :
        histExpr h q4 f g x =
        histExpr h1 a f g x + (1 + 2 * q8) * histExpr h1 a f g y +
        q8 * (∑ i : Fin q, h1[i.val] *
          ((2 * (f (x q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (x q - y i.val) -
            ‖g (x q) - g (y i.val)‖ ^ 2) +
           (2 * (f (y q) - f (y i.val)) - 2 * inner ℝ (g (y i.val)) (y q - y i.val) -
            ‖g (y q) - g (y i.val)‖ ^ 2))) +
        q8 * ((2 * (f (x q) - f (y q)) - 2 * inner ℝ (g (y q)) (x q - y q) -
          ‖g (x q) - g (y q)‖ ^ 2) +
          (q7 - 1) * (2 * (f (y q) - f (x q)) - 2 * inner ℝ (g (x q)) (y q - x q) -
            ‖g (y q) - g (x q)‖ ^ 2)) := by
      rw [hP1_eq, hP2_eq, hP3_eq, hP4_eq]
      unfold histExpr
      rw [hsum_split, hx_end]
      change S1 + qa q q7 + S2 - ‖C‖ ^ 2 - ((1 - q4) / q4 ^ 2) * ‖D‖ ^ 2 = _
      have hterm_mid : qa q q7 = q7 * (2 * (f (x q) - f (y q)) + ‖B‖ ^ 2 - 2 * inner ℝ B A) := by
        dsimp only [qa, A, B]
        have : x 0 - x q = -(x q - x 0) := by abel
        rw [this, inner_neg_right]; ring
      rw [hterm_mid]
      -- Expand all inner products and norms into the 10 scalar basis variables:
      -- ‖A‖², ‖B‖², ‖C‖², ‖D‖², ⟪A,B⟫, ⟪A,C⟫, ⟪A,D⟫, ⟪B,C⟫, ⟪B,D⟫, ⟪C,D⟫!
      have hn1 : ‖A - q7 • B‖ ^ 2 = ‖A‖ ^ 2 - 2 * q7 * inner ℝ A B + q7 ^ 2 * ‖B‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      have hn2 : ‖B - D‖ ^ 2 = ‖B‖ ^ 2 - 2 * inner ℝ B D + ‖D‖ ^ 2 := norm_sub_sq_real B D
      have hn3 : ‖D - B‖ ^ 2 = ‖B‖ ^ 2 - 2 * inner ℝ B D + ‖D‖ ^ 2 := by
        rw [norm_sub_rev, hn2]
      have hi1 : inner ℝ (A - q7 • B - C) A = ‖A‖ ^ 2 - q7 * inner ℝ A B - inner ℝ A C := by
        rw [inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq,
          real_inner_comm B A, real_inner_comm C A]; simp only [conj_trivial]
      have hi2 : inner ℝ (A - q7 • B - C) C = inner ℝ A C - q7 * inner ℝ B C - ‖C‖ ^ 2 := by
        rw [inner_sub_left, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq]
        simp only [conj_trivial]
      have hi3 : inner ℝ B (A - q7 • B - C) = inner ℝ A B - q7 * ‖B‖ ^ 2 - inner ℝ B C := by
        rw [inner_sub_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm B A]
      have hi4 : inner ℝ D (A - q7 • B - C) = inner ℝ A D - q7 * inner ℝ B D - inner ℝ C D := by
        rw [inner_sub_right, inner_sub_right, inner_smul_right,
          real_inner_comm D A, real_inner_comm D B, real_inner_comm D C]
      have hi5 : inner ℝ D (A - C) = inner ℝ A D - inner ℝ C D := by
        rw [inner_sub_right, real_inner_comm D A, real_inner_comm D C]
      have hi6 : inner ℝ B (C - A) = inner ℝ B C - inner ℝ A B := by
        rw [inner_sub_right, real_inner_comm B A]
      have hi7 : inner ℝ B A = inner ℝ A B := real_inner_comm A B
      rw [hn1, hn2, hn3, hi1, hi2, hi3, hi4, hi5, hi6, hi7, hmu_eq, q9]
      exact silver_alg_identity a q8 (f (x q)) (f (y q))
        (‖A‖ ^ 2) (‖B‖ ^ 2) (‖C‖ ^ 2) (‖D‖ ^ 2)
        (inner ℝ A B) (inner ℝ A C) (inner ℝ A D)
        (inner ℝ B C) (inner ℝ B D) (inner ℝ C D) S1 S2
        (ne_of_gt ha_pos) (ne_of_gt qo) hrho_sq
    rw [hident]
    exact add_nonneg (add_nonneg (add_nonneg hP1 (mul_nonneg (by linarith only [qo]) hP2))
      (mul_nonneg (le_of_lt qo) hP3)) (mul_nonneg (le_of_lt qo) hP4)

private lemma silverSchedule_isSComposable (m : ℕ) :
    IsSComposable (silverSchedule m) (silverRatio ^ m)⁻¹ := by
  refine ⟨silverSchedule_pos m, ?_, ?_, ?_⟩
  · rw [silverSchedule_sum m]
  · exact (silverSchedule_prod m).symm
  · intro E _ _ f g q1 x q6 qb hgd
    exact histExpr_implies_potential (silverSchedule_pos m)
      (by rw [silverSchedule_sum m]) q6 qb hgd
      (silver_histExpr_nonneg m f g x q6 hgd)

theorem main_proof :
    (∀ (h : List ℝ) (q4 q3 : ℝ),
      IsSComposable h q4 → 0 < q3 →
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (F : E → ℝ) (q1 : E) (x z : ℕ → E),
        ConvexOn ℝ Set.univ F →
        (∀ y : E, F q1 ≤ F y) →
        IsProxTrajectory F q3 h x z →
        F (z h.length) - F q1 ≤ q4 * ‖x 0 - q1‖ ^ 2 / (4 * q3)) ∧
      (∀ R : ℝ, 0 < R →
        ∃ (F : ℝ → ℝ) (q1 : ℝ) (x z : ℕ → ℝ),
          ConvexOn ℝ Set.univ F ∧
          (∀ y : ℝ, F q1 ≤ F y) ∧
          IsProxTrajectory F q3 h x z ∧
          ‖x 0 - q1‖ = R ∧
          F (z h.length) - F q1 = q4 * R ^ 2 / (4 * q3))) ∧
    (∀ (m : ℕ) (q3 : ℝ),
      1 ≤ m → 0 < q3 →
      (silverSchedule m).length = 2 ^ m - 1 ∧
      IsSComposable (silverSchedule m) (silverRatio ^ m)⁻¹ ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (F : E → ℝ) (q1 : E) (x z : ℕ → E),
        ConvexOn ℝ Set.univ F →
        (∀ y : E, F q1 ≤ F y) →
        IsProxTrajectory F q3 (silverSchedule m) x z →
        F (z (silverSchedule m).length) - F q1 ≤
          ‖x 0 - q1‖ ^ 2 / (4 * q3 * silverRatio ^ m)) ∧
      (∀ R : ℝ, 0 < R →
        ∃ (F : ℝ → ℝ) (q1 : ℝ) (x z : ℕ → ℝ),
          ConvexOn ℝ Set.univ F ∧
          (∀ y : ℝ, F q1 ≤ F y) ∧
          IsProxTrajectory F q3 (silverSchedule m) x z ∧
          ‖x 0 - q1‖ = R ∧
          F (z (silverSchedule m).length) - F q1 =
            R ^ 2 / (4 * q3 * silverRatio ^ m))) := by
  constructor
  · intro h q4 q3 hs hlam
    exact ⟨fun E _ _ F q1 x z hF qb ql => theorem1_upper hs hlam F q1 x z hF qb ql,
           fun R hR => theorem1_tight hs hlam hR⟩
  · intro m q3 _ hlam
    have hs := silverSchedule_isSComposable m
    refine ⟨silverSchedule_len m, hs, ?_, ?_⟩
    · intro E _ _ F q1 x z hF qb ql
      have hup := theorem1_upper hs hlam F q1 x z hF qb ql
      have qg : (silverRatio ^ m)⁻¹ * ‖x 0 - q1‖ ^ 2 / (4 * q3) =
          ‖x 0 - q1‖ ^ 2 / (4 * q3 * silverRatio ^ m) := by
        have qj : silverRatio ^ m ≠ 0 := pow_ne_zero m (ne_of_gt silverRatio_pos)
        field_simp
      rwa [qg] at hup
    · intro R hR
      obtain ⟨F, q1, x, z, hF, qb, ql, hx0, hval⟩ := theorem1_tight hs hlam hR
      have qg : (silverRatio ^ m)⁻¹ * R ^ 2 / (4 * q3) =
          R ^ 2 / (4 * q3 * silverRatio ^ m) := by
        have qj : silverRatio ^ m ≠ 0 := pow_ne_zero m (ne_of_gt silverRatio_pos)
        field_simp
      rw [qg] at hval
      exact ⟨F, q1, x, z, hF, qb, ql, hx0, hval⟩

end OMA.P_arxiv_2609_13765

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13765.main :=
  OMA.P_arxiv_2609_13765.main_proof

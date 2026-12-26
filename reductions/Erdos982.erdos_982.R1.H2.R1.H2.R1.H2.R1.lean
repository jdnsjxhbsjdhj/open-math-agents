import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1_H2_R1

/-
# Erdős 982: strict rational majorities and circular subsets

Credit: @NikitaSergeev07

This sharpens the two-thirds sufficient condition in the parent reduction by
Ethant35, using its rational sum estimate, bisector bound and outsider quota.
The rational sum estimate is based on Wu and Peng, Average pinned distances
in the rational plane, https://hexagonmath.org/2612.00264v1.

Take A to be the rational pins. Associate to an exterior target its
profile of squared distances to A. Choose a largest group U of profiles
whose differences have all coordinates in one rational line tℚ. Each
remaining target can share radii with U at most twice across A.

In the remainder, join two targets when their profile difference lies
in such a line for some nonzero t. Only these edges can have two
rational bisector witnesses. Each edge has at most |U|-2 common neighbors.
Inside one radius, a nonedge with a common neighbor is already connected
through that neighbor on the same radius. A weighted degree count bounds
the remaining loss of distinct radii.

In U itself, either no rational pin sees more than two points on any
radius, or a pin sees all of U on one circle. Combine the two estimates
with the number of rational radii already present, and keep the extra
unit of parity when the total number of vertices is odd.

The second argument uses a large circular subset, without any convexity
assumption, and applies to arbitrary sets with up to three exceptional
points in even order or four in odd order, from order 14 on. For related
results on subsets of an odd regular polygon see J. Lee, arXiv:2611.38615.
The asymptotic proposal https://hexagonmath.org/2612.03846v1 concerns
sufficiently large strictly convex polygons and is not used here.

At exactly half rational vertices, reveal the exterior vertices
in two batches, each with at least two targets. If each vertex in
the second batch meets earlier radii at most twice across the rational
pins, an unbalanced split yields a surplus from the smaller batch.
At balance, equality would require each batch to have even size, but
counting the radii at one pin with an old radius forces an odd size.

Thus any pair of exterior vertices extends one vertex at a time
by three matches until at most one exterior vertex remains. A linear
subspace over the rationals, containing 1 and the coordinates and
squared norms of those two vertices, must contain the corresponding
data of all but at most one vertex.

In a counterexample every exterior vertex lies on a rational bisector.
At least two of these vertices also reuse rational radii. Each of the
two then lies in a real quadratic field. There is no mixing of different
square roots on a rational line if both the coordinates and the squared
norm stay in their rational span. One of the fields therefore contains
all but at most one vertex. A last exception would itself see enough
radii, since the circumcenter of any noncollinear triple is in the field.
Hence H1 only needs configurations in a common real quadratic field. In H2,
every realization preserving the ties has a strict rational minority
and at least four points off every circle. The general problem stays open.
-/

/-
# Pinned distances in a circular core with three exceptional points

The theorem `three_exceptions` proves the pinned bound of Erdős problem 982 for
arbitrary sets of at least fourteen points in the Euclidean plane, provided
that all but three (for even order) or four (for odd order) lie on a circle.
No convexity is needed. The theorem `pinned_bound_of_core` also handles two
extra points, with a stronger bound when one of them is noncentral and off
the circle.
-/

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1.CircleCore

open scoped Real ComplexConjugate
open Finset

variable {ι : Type*} {K : Type*} [Field K]

open scoped Classical

private lemma polar_unit {x : ℂ} (hx : ‖x‖ = 1) :
    Complex.exp (x.arg * Complex.I) = x := by
  simpa [hx] using Complex.norm_mul_exp_arg_mul_I x

private lemma unit_ne_zero {x : ℂ} (hx : ‖x‖ = 1) : x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [hx]; norm_num)

private lemma arg_range {x : ℂ} (hx : ‖x‖ = 1) (hr : -(1:ℝ)/2 < x.re) :
    |x.arg| < 2 * π / 3 := by
  have ha : Real.cos (2 * π / 3) < Real.cos |x.arg| := by
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three,
      Real.cos_abs, Complex.cos_arg (unit_ne_zero hx), hx, div_one]
    linarith
  exact (Real.strictAntiOn_cos.lt_iff_gt
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi x⟩).mp ha

private lemma reflected_angles {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hz : ‖z‖ = 1) (he : x ^ 2 = y * z) :
    ∃ k : ℤ, y.arg + z.arg - 2 * x.arg = k * (2 * π) := by
  have e : Complex.exp (y.arg * Complex.I + z.arg * Complex.I) =
      Complex.exp (x.arg * Complex.I + x.arg * Complex.I) := by
    rw [Complex.exp_add, Complex.exp_add, polar_unit hx, polar_unit hy, polar_unit hz]
    exact he.symm.trans (sq x)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  refine ⟨k, ?_⟩
  have hi := congrArg Complex.im hk
  simp at hi
  linarith

private lemma separation {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (he : x ^ 2 = y * z) :
    2 * π ≤ |y.arg + z.arg - 2 * x.arg| ∨ y.arg + z.arg = 2 * x.arg := by
  obtain ⟨k,hk⟩ := reflected_angles hx hy hz he
  by_cases hk0 : k = 0
  · right
    rw [hk0, Int.cast_zero, zero_mul] at hk
    linarith
  left
  rw [hk, abs_mul, abs_of_pos (show 0 < 2 * π by positivity)]
  have he1 : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  exact le_mul_of_one_le_left (by positivity) he1

/-- If all points of a unit circle set lie in an arc shorter than 4π/3,
the two end radii cannot both pair all but three of the points once
there are at least nine points. -/
theorem short_arc_card_le_eight (T : Finset ι) (u : ι → ℂ)
    (hinj : Set.InjOn u ↑T) (hu : ∀ i ∈ T, ‖u i‖ = 1)
    (hleft : ∀ i ∈ T, -(1:ℝ)/2 < (u i).re)
    (hpair : ∀ i ∈ T, ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u i ^ 2 = u j₀ * u k₀))).card ≤ 3) : T.card ≤ 8 := by
  classical
  by_contra! h
  have ht := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨a, ha, hmin⟩ := T.exists_min_image (fun i => (u i).arg) ht
  obtain ⟨b, hb, hmax⟩ := T.exists_max_image (fun i => (u i).arg) ht
  let bad := insert a (insert b ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u a ^ 2 = u j₀ * u k₀)) ∪ (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u b ^ 2 = u j₀ * u k₀))))
  have small : bad.card ≤ 8 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h₁ := Finset.card_insert_le b ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u a ^ 2 = u j₀ * u k₀)) ∪ (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u b ^ 2 = u j₀ * u k₀)))
    have h₂ := Finset.card_union_le ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u a ^ 2 = u j₀ * u k₀))) ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u b ^ 2 = u j₀ * u k₀)))
    have h₃ := hpair a ha
    have h₄ := hpair b hb
    omega
  have nsub : ¬ T ⊆ bad := fun hsub => h.not_ge ((Finset.card_le_card hsub).trans small)
  obtain ⟨j,hj,hjb⟩ := Finset.not_subset.mp nsub
  simp only [bad, Finset.mem_insert, Finset.mem_union, mem_filter, hj, true_and,
    not_or, not_not] at hjb
  obtain ⟨hja,hjb,⟨k,hk,hka⟩,s,hs,hsb⟩ := hjb
  have harg : ∀ i ∈ T, ∀ j ∈ T, (u i).arg = (u j).arg → i = j := by
    intro i hi j hj he
    apply hinj hi hj
    rw [← polar_unit (hu i hi), ← polar_unit (hu j hj), he]
  have haj := lt_of_le_of_ne (hmin j hj) (fun he => hja (harg a ha j hj he).symm)
  have hjb' := lt_of_le_of_ne (hmax j hj) (fun he => hjb (harg j hj b hb he))
  have hki := hmin k hk
  have hks := hmax k hk
  have hsi := hmin s hs
  have hss := hmax s hs
  have low := (abs_lt.mp (arg_range (hu a ha) (hleft a ha))).1
  have high := (abs_lt.mp (arg_range (hu b hb) (hleft b hb))).2
  have g₁ := separation (hu a ha) (hu j hj) (hu k hk) hka
  have g₂ := separation (hu b hb) (hu j hj) (hu s hs) hsb
  rw [abs_of_pos (by linarith : 0 < (u j).arg + (u k).arg - 2 * (u a).arg)] at g₁
  rw [abs_of_neg (by linarith : (u j).arg + (u s).arg - 2 * (u b).arg < 0)] at g₂
  rcases g₁ with g₁|g₁ <;> rcases g₂ with g₂|g₂ <;> linarith

private lemma inv_unit {x : ℂ} (hx : ‖x‖ = 1) : x⁻¹ = conj x := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj', hx]
  norm_num

private lemma unit_square {x : ℂ} (hx : ‖x‖ = 1) : x.re ^ 2 + x.im ^ 2 = 1 := by
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hx]
  norm_num

private lemma chord_im {x y b : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (he : (b ^ 2 - b * (x + x⁻¹) + (x / y + y / x) - 1 = 0)) :
    b.im = 0 ∨ b.re = x.re := by
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_unit hx, inv_unit hy, sq] at he
  have hi := congrArg Complex.im he
  simp at hi
  have hm : b.im * (b.re - x.re) = 0 := by linarith
  exact (mul_eq_zero.mp hm).imp_right sub_eq_zero.mp

private lemma chord_bound {x y b : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hb : b.im = 0) (he : (b ^ 2 - b * (x + x⁻¹) + (x / y + y / x) - 1 = 0)) : ‖x-b‖ ≤ 2 := by
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_unit hx, inv_unit hy, sq] at he
  have hr := congrArg Complex.re he
  simp [hb] at hr
  have e : ‖x-b‖ ^ 2 = ‖x-y‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hb]
    nlinarith only [unit_square hy, hr]
  have hu := norm_sub_le x y
  rw [hx, hy] at hu
  nlinarith [norm_nonneg (x-y)]

private lemma same_re {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (he : x.re = y.re) : x = y ∨ x = conj y := by
  have hsq : x.im ^ 2 = y.im ^ 2 := by
    have h := unit_square hx
    rw [he] at h
    linarith [unit_square hy]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).imp (Complex.ext he)
    (fun h => Complex.ext he h)

private lemma real_of_three_matches {T : Finset ι} {u : ι → ℂ} {b : ℂ}
    (ht : 2 < T.card) (hinj : Set.InjOn u ↑T) (hu : ∀ i ∈ T, ‖u i‖ = 1)
    (hm : ∀ i ∈ T, ∃ y : ℂ, ‖y‖ = 1 ∧ (b ^ 2 - b * ((u i) + (u i)⁻¹) + ((u i) / y + y / (u i)) - 1 = 0)) : b.im = 0 := by
  by_contra hb
  have all_re : ∀ i ∈ T, b.re = (u i).re := by
    intro i hi
    obtain ⟨y,hy,he⟩ := hm i hi
    exact (chord_im (hu i hi) hy he).resolve_left hb
  obtain ⟨a,c,d,ha,hc,hd,hac,had,hcd⟩ := Finset.two_lt_card_iff.mp ht
  have h₁ := (same_re (hu c hc) (hu a ha) ((all_re c hc).symm.trans (all_re a ha))).resolve_left
    (fun e => hac (hinj hc ha e).symm)
  have h₂ := (same_re (hu d hd) (hu a ha) ((all_re d hd).symm.trans (all_re a ha))).resolve_left
    (fun e => had (hinj hd ha e).symm)
  exact hcd (hinj hc hd (h₁.trans h₂.symm))

private lemma in_arc {x b : ℂ} (hx : ‖x‖ = 1) (hb : b.im = 0) (hn : 0 ≤ b.re)
    (hl : 2 ≤ b.re ^ 2) (hd : ‖x-b‖ ≤ 2) : -(1:ℝ)/2 < x.re := by
  have hsq : ‖x-b‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (x-b)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hsq
  simp only [Complex.sub_re, Complex.sub_im, hb] at hsq
  by_contra! h
  have hbig : 1 < b.re := by nlinarith
  nlinarith [unit_square hx, mul_le_mul_of_nonneg_right h hn]

/-- A radial observer whose distances at nine or more anchors are chord lengths
has squared radius below two if each anchor misses at most three reflections.
Here the radial parameter is allowed to be complex initially. -/
theorem radial_bound {T : Finset ι} {u : ι → ℂ} {b : ℂ} (ht : 8 < T.card)
    (hinj : Set.InjOn u ↑T) (hu : ∀ i ∈ T, ‖u i‖ = 1)
    (hpair : ∀ i ∈ T, ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u i ^ 2 = u j₀ * u k₀))).card ≤ 3)
    (hm : ∀ i ∈ T, ∃ y : ℂ, ‖y‖ = 1 ∧ (b ^ 2 - b * ((u i) + (u i)⁻¹) + ((u i) / y + y / (u i)) - 1 = 0)) :
    b.im = 0 ∧ b.re ^ 2 < 2 := by
  have hb := real_of_three_matches (by omega : 2 < T.card) hinj hu hm
  refine ⟨hb, ?_⟩
  have bounds : ∀ i ∈ T, ‖u i - b‖ ≤ 2 := by
    intro i hi
    obtain ⟨y,hy,he⟩ := hm i hi
    exact chord_bound (hu i hi) hy hb he
  by_contra! hl
  rcases le_total 0 b.re with hn|hn
  · exact ht.not_ge (short_arc_card_le_eight T u hinj hu
      (fun i hi => in_arc (hu i hi) hb hn hl (bounds i hi)) hpair)
  · apply ht.not_ge
    refine short_arc_card_le_eight T (fun i => -u i)
      (fun i hi j hj he => hinj hi hj (neg_injective he)) (fun i hi => ?_) ?_ ?_
    · simpa only [norm_neg] using hu i hi
    · intro i hi
      exact in_arc (b := -b) (x := -u i) (by simpa using hu i hi) (by simp [hb])
        (by simpa using hn) (by simpa using hl)
        (by rw [neg_sub_neg, norm_sub_rev]; exact bounds i hi)
    · intro i hi
      have he : (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, (-u i) ^ 2 = (-u j₀) * (-u k₀))) = (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u i ^ 2 = u j₀ * u k₀)) := by
        ext j
        simp only [mem_filter, neg_sq, neg_mul_neg]
      rw [he]
      exact hpair i hi

private lemma torsion_inv {x : K} (hx : IsOfFinOrder x) : IsOfFinOrder x⁻¹ := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [inv_pow, e, inv_one]⟩

private lemma integral_torsion {x : K} (hx : IsOfFinOrder x) : IsIntegral ℤ x := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact IsIntegral.of_pow hn (by rw [e]; exact isIntegral_one)

private lemma norm_image_torsion (σ : K →+* ℂ) {x : K} (hx : IsOfFinOrder x) :
    ‖σ x‖ = 1 := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, e, map_one]) hn.ne'

open Polynomial in
private lemma integral_quadratic {b p q : K} (hp : IsIntegral ℤ p) (hq : IsIntegral ℤ q)
    (he : b^2 + (p*b + q) = 0) : IsIntegral ℤ b := by
  let c : integralClosure ℤ K := ⟨p,hp⟩
  let d : integralClosure ℤ K := ⟨q,hq⟩
  apply isIntegral_trans (A := integralClosure ℤ K)
  refine ⟨X^2 + (C c * X + C d), monic_X_pow_add (degree_linear_le.trans_lt ?_), ?_⟩
  · norm_num
  · simp only [eval₂_add, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C]
    exact he

private lemma integral_chord {b x y : K} (hx : IsOfFinOrder x) (hy : IsOfFinOrder y)
    (he : (b ^ 2 - b * (x + x⁻¹) + (x / y + y / x) - 1 = 0)) : IsIntegral ℤ b := by
  have h₁ := (integral_torsion hx).add (integral_torsion (torsion_inv hx))
  have h₂ := integral_torsion (hx.mul (torsion_inv hy))
  have h₃ := integral_torsion (hy.mul (torsion_inv hx))
  refine integral_quadratic h₁.neg ((h₂.add h₃).sub isIntegral_one) ?_
  simp only [div_eq_mul_inv] at he
  linear_combination he

private lemma chord_map {L : Type*} [Field L] (σ : K →+* L)
    {b x y : K} (he : (b ^ 2 - b * (x + x⁻¹) + (x / y + y / x) - 1 = 0)) : ((σ b) ^ 2 - (σ b) * ((σ x) + (σ x)⁻¹) + ((σ x) / (σ y) + (σ y) / (σ x)) - 1 = 0) := by
  simpa only [map_sub, map_pow, map_mul, map_add, map_inv₀, map_div₀, map_one, map_zero]
    using congrArg σ he

private lemma losses_map {L : Type*} [Field L] [DecidableEq L] [DecidableEq K] (σ : K →+* L) (T : Finset ι)
    (u : ι → K) (i : ι) : (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, σ (u i) ^ 2 = σ (u j₀) * σ (u k₀))) = (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u i ^ 2 = u j₀ * u k₀)) := by
  ext j
  simp only [mem_filter, ← map_pow, ← map_mul, σ.injective.eq_iff]

private lemma square_close {b : ℂ} (hb : b ≠ 0) (hi : b.im = 0) (hr : b.re ^ 2 < 2) :
    ‖b^2 - 1‖ < 1 := by
  have hb' : (b.re : ℂ) = b := Complex.ext rfl (by simpa using hi.symm)
  have hr0 : b.re ≠ 0 := by
    intro he
    apply hb
    rw [← hb', he, Complex.ofReal_zero]
  calc
    ‖b^2 - 1‖ = ‖((b.re^2 - 1 : ℝ) : ℂ)‖ := by rw [Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one, hb']
    _ = |b.re^2 - 1| := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ < 1 := abs_lt.mpr ⟨by linarith [sq_pos_of_ne_zero hr0], by linarith⟩

/-- In a number field, if all anchor coordinates are roots of unity and the
chord equations cover this many anchors, the squared radius must equal one.
The witnesses y need not belong to the anchor set. -/
theorem radial_rigidity [NumberField K] [DecidableEq K] (T : Finset ι) (u : ι → K) (b : K)
    (ht : 8 < T.card) (hinj : Set.InjOn u ↑T) (hu : ∀ i ∈ T, IsOfFinOrder (u i))
    (hb : b ≠ 0) (hpair : ∀ i ∈ T, ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u i ^ 2 = u j₀ * u k₀))).card ≤ 3)
    (hm : ∀ i ∈ T, ∃ y : K, IsOfFinOrder y ∧ (b ^ 2 - b * ((u i) + (u i)⁻¹) + ((u i) / y + y / (u i)) - 1 = 0)) : b ^ 2 = 1 := by
  have hlt : ∀ σ : K →+* ℂ, ‖σ (b ^ 2 - 1)‖ < 1 := by
    intro σ
    have inj : Set.InjOn (fun i => σ (u i)) ↑T :=
      fun i hi j hj he => hinj hi hj (σ.injective he)
    have pair : ∀ i ∈ T, ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, σ (u i) ^ 2 = σ (u j₀) * σ (u k₀)))).card ≤ 3 := by
      intro i hi
      rw [losses_map]
      exact hpair i hi
    have hmatches : ∀ i ∈ T, ∃ y : ℂ, ‖y‖ = 1 ∧ ((σ b) ^ 2 - (σ b) * ((σ (u i)) + (σ (u i))⁻¹) + ((σ (u i)) / y + y / (σ (u i))) - 1 = 0) := by
      intro i hi
      obtain ⟨y,hy,he⟩ := hm i hi
      exact ⟨σ y, norm_image_torsion σ hy, chord_map σ he⟩
    obtain ⟨hi,hr⟩ := radial_bound ht inj (fun i h => norm_image_torsion σ (hu i h)) pair hmatches
    rw [map_sub, map_pow, map_one]
    exact square_close (fun e => hb (σ.injective (e.trans (map_zero σ).symm))) hi hr
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  obtain ⟨y,hy,he⟩ := hm i hi
  have hbi := integral_chord (hu i hi) hy he
  by_contra hb2
  obtain ⟨n,hn,heq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ
    (sub_ne_zero.mpr hb2) ((hbi.pow 2).sub isIntegral_one) (fun σ => (hlt σ).le)
  let σ : K →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  have htorsion : IsOfFinOrder (b ^ 2 - 1) := isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,heq⟩
  exact (hlt σ).ne (norm_image_torsion σ htorsion)

private lemma finite_order_of_image {L : Type*} [Field L] (σ : K →+* L)
    {x : K} (h : IsOfFinOrder (σ x)) : IsOfFinOrder x := by
  obtain ⟨n,hn,e⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,σ.injective ?_⟩
  rw [map_pow, map_one, e]

/-- The rigidity statement for complex roots of unity, with no supplied
number field or common denominator. -/
theorem complex_rigidity (T : Finset ι) (u : ι → ℂ) (b : ℂ)
    (ht : 8 < T.card) (hinj : Set.InjOn u ↑T) (hu : ∀ i ∈ T, IsOfFinOrder (u i))
    (hb : b ≠ 0) (hpair : ∀ i ∈ T, ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, u i ^ 2 = u j₀ * u k₀))).card ≤ 3)
    (hm : ∀ i ∈ T, ∃ y : ℂ, IsOfFinOrder y ∧ (b ^ 2 - b * ((u i) + (u i)⁻¹) + ((u i) / y + y / (u i)) - 1 = 0)) : b ^ 2 = 1 := by
  classical
  choose! v hv he using hm
  let A := insert b (T.image u ∪ T.image v)
  have hau : ∀ i ∈ T, u i ∈ A :=
    fun i hi => mem_insert_of_mem (mem_union_left _ (mem_image_of_mem u hi))
  have hav : ∀ i ∈ T, v i ∈ A :=
    fun i hi => mem_insert_of_mem (mem_union_right _ (mem_image_of_mem v hi))
  have hab : b ∈ A := mem_insert_self _ _
  have hain : ∀ x ∈ A, IsIntegral ℤ x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨i,hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      exact integral_chord (hu i hi) (hv i hi) (he i hi)
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact integral_torsion (hu i hi)
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact integral_torsion (hv i hi)
  let E := IntermediateField.adjoin ℚ (↑A : Set ℂ)
  let _ : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun x hx => (hain x hx).tower_top)
  let _ : NumberField E := NumberField.mk
  let ρ : E →+* ℂ := E.val.toRingHom
  let k (x : ℂ) : E :=
    if h : x ∈ A then ⟨x, IntermediateField.subset_adjoin ℚ (↑A : Set ℂ) h⟩ else 0
  have hk : ∀ x ∈ A, ρ (k x) = x := by
    intro x hx
    dsimp only [k]
    rw [dif_pos hx]
    rfl
  let f := fun i => k (u i)
  have hfu : ∀ i ∈ T, ρ (f i) = u i := fun i hi => hk _ (hau i hi)
  have hfv : ∀ i ∈ T, ρ (k (v i)) = v i := fun i hi => hk _ (hav i hi)
  have hfi : Set.InjOn f ↑T := by
    intro i hi j hj e
    apply hinj hi hj
    rw [← hfu i hi, ← hfu j hj, e]
  have hft : ∀ i ∈ T, IsOfFinOrder (f i) := by
    intro i hi
    apply finite_order_of_image ρ
    rw [hfu i hi]
    exact hu i hi
  have hfb : k b ≠ 0 := by
    intro e
    exact hb (by rw [← hk b hab, e, map_zero])
  have hfm : ∀ i ∈ T, ∃ y : E, IsOfFinOrder y ∧ ((k b) ^ 2 - (k b) * ((f i) + (f i)⁻¹) + ((f i) / y + y / (f i)) - 1 = 0) := by
    intro i hi
    refine ⟨k (v i), finite_order_of_image ρ (by rw [hfv i hi]; exact hv i hi), ?_⟩
    apply ρ.injective
    simp only [map_sub, map_pow, map_mul, map_add, map_inv₀, map_div₀, map_one, map_zero,
      hk b hab, hfu i hi, hfv i hi]
    exact he i hi
  have h := congrArg ρ (radial_rigidity T f (k b) ht hfi hft hfb (by
    intro i hi
    apply le_trans _ (hpair i hi)
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hj,hno⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hj, ?_⟩
    rintro ⟨l,hl,e⟩
    apply hno
    exact ⟨l,hl,ρ.injective (by rw [map_pow, map_mul, hfu i hi, hfu j hj, hfu l hl, e])⟩) hfm)
  simpa only [map_pow, hk b hab, map_one] using h

private lemma finite_squaring {D : Finset ℂ} {x : ℂ} (hx : x ∈ D) (hne : x ≠ 0)
    (hclosed : ∀ y ∈ D, y^2 ∈ D) : IsOfFinOrder x := by
  have hm : Set.MapsTo (fun n : ℕ => x ^ (2^n : ℕ)) Set.univ (↑D : Set ℂ) := by
    intro n _
    change x ^ (2^n : ℕ) ∈ D
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [pow_succ 2, pow_mul]
      exact hclosed _ (ih (Set.mem_univ _))
  obtain ⟨i,_,j,_,hneij,he⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo Set.infinite_univ hm D.finite_toSet
  have aux : ∀ k l : ℕ, k < l → x^k = x^l → IsOfFinOrder x := by
    intro k l hlt hkl
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨l-k, by omega, ?_⟩
    rw [pow_sub₀ x hne hlt.le, ← hkl, mul_inv_cancel₀ (pow_ne_zero _ hne)]
  rcases hneij.lt_or_gt with h|h
  · exact aux _ _ (Nat.pow_lt_pow_right (by decide : 1 < 2) h) he
  · exact aux _ _ (Nat.pow_lt_pow_right (by decide : 1 < 2) h) he.symm

/-- Two reflections can be applied to a common point, so all quotients
belong to a finite set closed under squaring. -/
theorem torsion_quotient {S : Finset ℂ} (hs : 4 < S.card) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hl : ∀ x ∈ S, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card ≤ 2) {a b : ℂ} (ha : a ∈ S) (hb : b ∈ S) :
    IsOfFinOrder (a / b) := by
  classical
  let D := (S ×ˢ S).image fun t => t.1 / t.2
  have hD : ∀ x ∈ S, ∀ y ∈ S, x / y ∈ D := by
    intro x hx y hy
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  refine finite_squaring (hD a ha b hb)
    (div_ne_zero (unit_ne_zero (hu a ha)) (unit_ne_zero (hu b hb))) ?_
  intro t ht
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  change x ∈ S at hx
  change y ∈ S at hy
  have hbad : ¬ S ⊆ (S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀)) ∪ (S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, y ^ 2 = j₀ * k₀)) := by
    intro hsub
    have h := (card_le_card hsub).trans (card_union_le _ _)
    have h₁ := hl x hx
    have h₂ := hl y hy
    omega
  obtain ⟨j,hj,hgood⟩ := Finset.not_subset.mp hbad
  simp only [mem_union, mem_filter, hj, true_and, not_or, not_not] at hgood
  obtain ⟨⟨k,hk,hxk⟩,l,hl',hyl⟩ := hgood
  change (x/y)^2 ∈ D
  rw [div_pow, hxk, hyl, mul_div_mul_left _ _ (unit_ne_zero (hu j hj))]
  exact hD k hk l hl'

private lemma pair_product {z x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hne : x ≠ y) (hd : dist z x = dist z y) : z = x*y*conj z := by
  have he : (z-x) * (conj z - x⁻¹) = (z-y) * (conj z - y⁻¹) := by
    rw [inv_unit hx, inv_unit hy, ← map_sub, ← map_sub, Complex.mul_conj', Complex.mul_conj']
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    rw [hd]
  have hx0 := unit_ne_zero hx
  have hy0 := unit_ne_zero hy
  field_simp at he
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (x-y) * (z-x*y*conj z) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr hne)
  linear_combination he

private lemma chord_of_dist {x y : ℂ} {b : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hd : dist x (b : ℂ) = dist x y) : ((b : ℂ) ^ 2 - (b : ℂ) * (x + x⁻¹) + (x / y + y / x) - 1 = 0) := by
  have he : (x-b) * (x⁻¹-b) = (x-y) * (x⁻¹-y⁻¹) := by
    rw [inv_unit hx, inv_unit hy, ← Complex.conj_ofReal b, ← map_sub]
    rw [Complex.conj_ofReal, ← map_sub, Complex.mul_conj', Complex.mul_conj']
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    rw [hd]
  simp only [div_eq_mul_inv]
  linear_combination he + (mul_inv_cancel₀ (unit_ne_zero hy))

private lemma losses_mono {T S : Finset ℂ} (hsub : T ⊆ S)
    (hu : ∀ x ∈ S, ‖x‖ = 1) (a : ℂ) :
    ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, a ^ 2 = j₀ * k₀))).card ≤ ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, a ^ 2 = j₀ * k₀))).card + (S \ T).card := by
  classical
  let B := (S \ T).image (fun x => a^2 / x)
  have h : (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, a ^ 2 = j₀ * k₀)) ⊆ ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, a ^ 2 = j₀ * k₀))) ∪ B := by
    intro j hj
    obtain ⟨hj,hno⟩ := mem_filter.mp hj
    by_cases h : ∃ k ∈ S, a ^ 2 = j*k
    · obtain ⟨k,hk,e⟩ := h
      have hkt : k ∉ T := fun hkt => hno ⟨k,hkt,e⟩
      exact mem_union_right _ (mem_image.mpr ⟨k,mem_sdiff.mpr ⟨hk,hkt⟩,
        (div_eq_iff (unit_ne_zero (hu k hk))).mpr e⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hsub hj,h⟩)
  exact (card_le_card h).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

/-- An off-center observer with a repeated distance to the core and old
chord lengths at all but one anchor must itself lie on the circle. -/
theorem on_circle_of_almost_all_matches (S T : Finset ℂ) (z : ℂ)
    (hs : 10 ≤ S.card) (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hl : ∀ x ∈ S, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card ≤ 2)
    (ht : T ⊆ S) (hone : (S \ T).card ≤ 1) (hz : z ≠ 0)
    (hp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist z a = dist z b)
    (hm : ∀ x ∈ T, ∃ y ∈ S, dist x z = dist x y) : ‖z‖ = 1 := by
  classical
  obtain ⟨a,ha,b,hb,hne,hd⟩ := hp
  let w := z / (‖z‖ : ℂ)
  have hw : ‖w‖ = 1 := by
    rw [show w = z / (‖z‖ : ℂ) from rfl, norm_div, Complex.norm_of_nonneg (norm_nonneg _)]
    exact div_self (norm_ne_zero_iff.mpr hz)
  have hw0 := unit_ne_zero hw
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hw2 : w^2 = a*b := by
    rw [show w = z / (‖z‖ : ℂ) from rfl, div_pow]
    apply (div_eq_iff (pow_ne_zero 2 hn)).mpr
    rw [← Complex.mul_conj']
    linear_combination z * pair_product (hu a ha) (hu b hb) hne hd
  have hwz : z / w = (‖z‖ : ℂ) := by
    apply (div_eq_iff hw0).mpr
    dsimp [w]
    field_simp
  have htor : ∀ x ∈ S, IsOfFinOrder (x / w) := by
    intro x hx
    apply IsOfFinOrder.of_pow (n := 2) _ (by decide)
    rw [div_pow, hw2, sq, ← div_mul_div_comm]
    exact (torsion_quotient (by omega) hu hl hx ha).mul (torsion_quotient (by omega) hu hl hx hb)
  have hcard := card_sdiff_add_card_eq_card ht
  have hinj : Set.InjOn (fun x => x / w) ↑T := by
    intro x hx y hy e
    exact (div_left_inj' hw0).mp e
  have hloss : ∀ x ∈ T, ((T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, (x / w) ^ 2 = (j₀ / w) * (k₀ / w)))).card ≤ 3 := by
    intro x hx
    have e : (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, (x / w) ^ 2 = (j₀ / w) * (k₀ / w))) = (T.filter (fun j₀ => ¬ ∃ k₀ ∈ T, x ^ 2 = j₀ * k₀)) := by
      ext j
      simp only [mem_filter, div_pow, div_mul_div_comm, ← sq, div_left_inj' (pow_ne_zero 2 hw0)]
    rw [e]
    exact (losses_mono ht hu x).trans (Nat.add_le_add (hl x (ht hx)) hone)
  have hmatches : ∀ x ∈ T, ∃ y : ℂ, IsOfFinOrder y ∧ ((‖z‖ : ℂ) ^ 2 - (‖z‖ : ℂ) * ((x/w) + (x/w)⁻¹) + ((x/w) / y + y / (x/w)) - 1 = 0) := by
    intro x hx
    obtain ⟨y,hy,he⟩ := hm x hx
    refine ⟨y/w, htor y hy, chord_of_dist (htor x (ht hx)).norm_eq_one (htor y hy).norm_eq_one ?_⟩
    rw [← hwz, Complex.dist_eq, Complex.dist_eq, div_sub_div_same, div_sub_div_same,
      norm_div (x-z) w, norm_div (x-y) w, ← Complex.dist_eq, ← Complex.dist_eq, he]
  have hsq := complex_rigidity T _ _ (by omega) hinj
    (fun x hx => htor x (ht hx)) hn hloss hmatches
  have hh : ‖z‖ ^ 2 = 1 := by exact_mod_cast hsq
  nlinarith [norm_nonneg z]

private lemma centered_product {x a b : ℂ} (hx : ‖x‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hne : a ≠ b) (hd : dist x a = dist x b) : x^2 = a*b := by
  have he := pair_product ha hb hne hd
  rw [← inv_unit hx, ← div_eq_mul_inv] at he
  exact (sq x).trans ((eq_div_iff (unit_ne_zero hx)).mp he)

private lemma fiber_card_le_two {X : Finset ℂ} {x : ℂ} (hx : ‖x‖ = 1)
    (hu : ∀ y ∈ X, ‖y‖ = 1) (d : ℝ) : (X.filter (fun y => dist x y = d)).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := Finset.two_lt_card_iff.mp h
  rw [mem_filter] at ha hb hc
  have e₁ := centered_product hx (hu a ha.1) (hu b hb.1) hab (ha.2.trans hb.2.symm)
  have e₂ := centered_product hx (hu a ha.1) (hu c hc.1) hac (ha.2.trans hc.2.symm)
  exact hbc (mul_left_cancel₀ (unit_ne_zero (hu a ha.1)) (e₁.symm.trans e₂))

/-- Every isolated neighbour consumes one of the slots in a two-point fiber. -/
private lemma isolated_cost {X B : Finset ℂ} {x : ℂ} (hx : ‖x‖ = 1)
    (hu : ∀ y ∈ X, ‖y‖ = 1) (hsub : B ⊆ X)
    (hiso : ∀ y ∈ B, ∀ z ∈ X, dist x y = dist x z → y = z) :
    X.card + B.card ≤ (X.image (dist x)).card * 2 := by
  classical
  let D := X.image (dist x)
  have hm : Set.MapsTo (dist x) ↑X ↑D := fun y hy => mem_image_of_mem _ hy
  have hn : Set.MapsTo (dist x) ↑B ↑D := fun y hy => hm (hsub hy)
  rw [card_eq_sum_card_fiberwise hm, card_eq_sum_card_fiberwise hn, ← sum_add_distrib]
  change _ ≤ D.card * 2
  rw [← Finset.sum_const_nat (s := D) (f := fun _ => 2) (fun _ _ => rfl)]
  apply Finset.sum_le_sum
  intro d _
  by_cases h : (B.filter (fun y => dist x y = d)).Nonempty
  · obtain ⟨y,hy⟩ := h
    rw [mem_filter] at hy
    have h₁ : (X.filter (fun z => dist x z = d)).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      rw [mem_filter] at ha hb
      exact (hiso y hy.1 a ha.1 (hy.2.trans ha.2.symm)).symm.trans
        (hiso y hy.1 b hb.1 (hy.2.trans hb.2.symm))
    exact Nat.add_le_add h₁ ((card_le_card (filter_subset_filter _ hsub)).trans h₁)
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, card_empty, Nat.add_zero]
    exact fiber_card_le_two hx hu d

private lemma pins_mono {P S : Finset ℂ} (h : S ⊆ P) (x : ℂ) : ((S.erase x).image (dist x)) ⊆ ((P.erase x).image (dist x)) :=
  image_mono _ (erase_subset_erase x h)

private lemma losses_cost {S : Finset ℂ} (hu : ∀ y ∈ S, ‖y‖ = 1)
    {x : ℂ} (hx : x ∈ S) :
    S.card - 1 + ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card ≤ ((S.erase x).image (dist x)).card * 2 := by
  rw [← card_erase_of_mem hx]
  apply isolated_cost (hu x hx) (fun y hy => hu y (mem_erase.mp hy).2)
  · intro y hy
    obtain ⟨hy,hno⟩ := mem_filter.mp hy
    refine mem_erase.mpr ⟨?_,hy⟩
    intro e
    exact hno ⟨x,hx,by simp [e,sq]⟩
  · intro y hy z hz hd
    obtain ⟨hy,hno⟩ := mem_filter.mp hy
    have hzs := (mem_erase.mp hz).2
    by_contra hne
    exact hno ⟨z,hzs,centered_product (hu x hx) (hu y hy) (hu z hzs) hne hd⟩

private lemma no_antipode {S : Finset ℂ} {l : ℕ} (hs : S.card = 2*l+1)
    (hu : ∀ y ∈ S, ‖y‖ = 1) {x : ℂ} (hx : x ∈ S)
    (hpin : ((S.erase x).image (dist x)).card ≤ l) : -x ∉ S := by
  intro hneg
  have hx0 := unit_ne_zero (hu x hx)
  have hsub : ({-x} : Finset ℂ) ⊆ S.erase x := by
    rw [singleton_subset_iff, mem_erase]
    exact ⟨fun h => hx0 (by linear_combination -h / 2), hneg⟩
  have hcost : (S.erase x).card + ({-x} : Finset ℂ).card ≤ ((S.erase x).image (dist x)).card * 2 := by
    apply isolated_cost (hu x hx) (fun y hy => hu y (mem_erase.mp hy).2) hsub
    intro y hy z hz hd
    have e := mem_singleton.mp hy
    subst y
    by_contra hne
    have eq := centered_product (hu x hx) (hu _ hneg) (hu z (mem_erase.mp hz).2) hne hd
    apply hne
    apply mul_left_cancel₀ hx0
    linear_combination -eq
  rw [card_erase_of_mem hx, card_singleton] at hcost
  omega

private lemma reflected_mem {S : Finset ℂ} (hu : ∀ y ∈ S, ‖y‖ = 1)
    {a : ℂ} (hl : ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, a ^ 2 = j₀ * k₀))).card = 0) {j : ℂ} (hj : j ∈ S) :
    a ^ 2 / j ∈ S := by
  have he : ∃ k ∈ S, a ^ 2 = j*k := by
    by_contra hno
    have h : j ∈ (S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, a ^ 2 = j₀ * k₀)) := mem_filter.mpr ⟨hj,hno⟩
    rw [card_eq_zero.mp hl] at h
    exact notMem_empty _ h
  obtain ⟨k,hk,h⟩ := he
  rw [h, mul_div_cancel_left₀ k (unit_ne_zero (hu j hj))]
  exact hk

private lemma rotation_closed {S : Finset ℂ} (hu : ∀ y ∈ S, ‖y‖ = 1)
    {a b : ℂ} (ha : ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, a ^ 2 = j₀ * k₀))).card = 0) (hb : ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, b ^ 2 = j₀ * k₀))).card = 0)
    (hb0 : b ≠ 0) {j : ℂ} (hj : j ∈ S) : (a/b)^2 * j ∈ S := by
  have hj0 := unit_ne_zero (hu j hj)
  have h := reflected_mem hu ha (reflected_mem hu hb hj)
  rwa [show (a/b)^2 * j = a^2 / (b^2 / j) by field_simp]

private lemma rotate_losses {S : Finset ℂ} {r : ℂ} (hrot : ∀ j ∈ S, r*j ∈ S)
    {x j : ℂ} (hj : j ∈ (S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))) : r*j ∈ (S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀)) := by
  obtain ⟨hj,hno⟩ := mem_filter.mp hj
  refine mem_filter.mpr ⟨hrot j hj, ?_⟩
  rintro ⟨k,hk,e⟩
  exact hno ⟨r*k,hrot k hk,by simpa only [mul_assoc, mul_comm, mul_left_comm] using e⟩

private lemma all_reflections {S : Finset ℂ} (hu : ∀ y ∈ S, ‖y‖ = 1)
    (hl : ∀ x ∈ S, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card ≤ 2)
    {a b : ℂ} (haan : -a ∉ S) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    (hla : ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, a ^ 2 = j₀ * k₀))).card = 0) (hlb : ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, b ^ 2 = j₀ * k₀))).card = 0) :
    ∀ x ∈ S, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card = 0 := by
  let r := (a/b)^2
  have ha0 := unit_ne_zero (hu a ha)
  have hb0 := unit_ne_zero (hu b hb)
  have hr0 : r ≠ 0 := pow_ne_zero _ (div_ne_zero ha0 hb0)
  have hrot : ∀ j ∈ S, r*j ∈ S := fun _ hj => rotation_closed hu hla hlb hb0 hj
  have hr1 : r ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.mp h with h|h
    · exact hab ((div_eq_one_iff_eq hb0).mp h)
    · have he := (div_eq_iff hb0).mp h
      exact haan (by rw [show -a = b by linear_combination -he]; exact hb)
  have hr2 : r^2 ≠ 1 := by
    intro h
    have hr := (sq_eq_one_iff.mp h).resolve_left hr1
    exact haan (by simpa [hr] using hrot a ha)
  intro x hx
  by_contra hn
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.pos_of_ne_zero hn)
  have hj0 := unit_ne_zero (hu j (mem_filter.mp hj).1)
  have hrj := rotate_losses hrot hj
  have hrrj := rotate_losses hrot hrj
  have hne : j ≠ r*j := fun h =>
    hr1 (mul_right_cancel₀ hj0 (h.symm.trans (one_mul j).symm))
  apply (hl x hx).not_gt
  refine two_lt_card_iff.mpr ⟨j,r*j,r*(r*j),hj,hrj,hrrj,hne,?_,?_⟩
  · intro e
    apply hr2
    apply mul_right_cancel₀ hj0
    rw [sq, mul_assoc, ← e, one_mul]
  · exact fun e => hne (mul_left_cancel₀ hr0 e)

private lemma rotation_order {S : Finset ℂ} (hu : ∀ y ∈ S, ‖y‖ = 1)
    {r : ℂ} (hr : r ≠ 0) (hrot : ∀ j ∈ S, r*j ∈ S) : r ^ S.card = 1 := by
  have hi : Set.InjOn (fun j => r*j) ↑S := fun _ _ _ _ e => mul_left_cancel₀ hr e
  have he : S.image (fun j => r*j) = S :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hrot) (card_image_of_injOn hi).ge
  have hp := prod_image (f := fun z : ℂ => z) hi
  rw [he, prod_mul_distrib, prod_const] at hp
  exact mul_right_cancel₀ (prod_ne_zero_iff.mpr (fun x hx => unit_ne_zero (hu x hx)))
    (hp.symm.trans (one_mul _).symm)

private lemma regular_of_reflections {S : Finset ℂ} {l : ℕ} (hs : S.card = 2*l+1)
    (hu : ∀ y ∈ S, ‖y‖ = 1) {a : ℂ} (ha : a ∈ S) (han : -a ∉ S)
    (hl : ∀ x ∈ S, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card = 0) :
    ∀ x ∈ S, ∀ y ∈ S, (x/y)^S.card = 1 := by
  have ha0 := unit_ne_zero (hu a ha)
  have hp : ∀ x ∈ S, (x/a)^S.card = 1 := by
    intro x hx
    let r := x/a
    have hr : r ≠ 0 := div_ne_zero (unit_ne_zero (hu x hx)) ha0
    have hrot : ∀ j ∈ S, r^2*j ∈ S := fun _ hj => rotation_closed hu (hl x hx) (hl a ha) ha0 hj
    have he := rotation_order hu (pow_ne_zero 2 hr) hrot
    rw [← pow_mul, Nat.mul_comm, pow_mul] at he
    refine (sq_eq_one_iff.mp he).resolve_right ?_
    intro hneg
    have hclosed : ∀ k : ℕ, (r^2)^k * x ∈ S := by
      intro k
      induction k with
      | zero => simpa using hx
      | succ k ih =>
        rw [pow_succ', mul_assoc]
        exact hrot _ ih
    apply han
    have e : (r^2)^l * x = -a := by
      calc
        (r^2)^l * x = r^S.card * a := by
          rw [hs, pow_succ r (2*l), mul_assoc, ← pow_mul, show r*a = x from div_mul_cancel₀ _ ha0]
        _ = -a := by rw [hneg, neg_one_mul]
    rw [← e]
    exact hclosed l
  intro x hx y hy
  rw [← div_div_div_cancel_right₀ ha0, div_pow, hp x hx, hp y hy, div_one]

/-- In a set of at least eleven odd-numbered circular anchors and a point off
the circle distinct from its center, a small pinned-distance count at every
point forces the anchors to be a full regular polygon. Additional points in P
are allowed. -/
theorem regular_core_of_small_pins {S P : Finset ℂ} {l : ℕ} (hl : 5 ≤ l)
    (hs : S.card = 2*l+1) (hu : ∀ y ∈ S, ‖y‖ = 1) (hsp : S ⊆ P)
    {z : ℂ} (hz : z ∈ P) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1)
    (hp : ∀ x ∈ P, ((P.erase x).image (dist x)).card ≤ l+1) :
    ∀ x ∈ S, ∀ y ∈ S, (x/y)^S.card = 1 := by
  classical
  have loss : ∀ x ∈ S, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card ≤ 2 := by
    intro x hx
    have hcost := losses_cost hu hx
    have hsmall := (card_le_card (pins_mono hsp x)).trans (hp x (hsp hx))
    omega
  have hzs : z ∉ S := fun he => hz1 (hu z he)
  have hrep : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist z a = dist z b := by
    have hsmall : ((P.erase z).image (dist z)).card < S.card := by have := hp z hz; omega
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsmall
    intro x hx
    exact mem_image_of_mem _ ((Finset.subset_erase.mpr ⟨hsp,hzs⟩) hx)
  let T := S.filter fun x => dist x z ∈ ((S.erase x).image (dist x))
  have hsub : T ⊆ S := filter_subset _ _
  have hmany : 1 < (S \ T).card := by
    by_contra! h
    apply hz1
    apply on_circle_of_almost_all_matches S T z (by omega) hu loss hsub h hz0 hrep
    intro x hx
    obtain ⟨y,hy,he⟩ := mem_image.mp (mem_filter.mp hx).2
    exact ⟨y,(mem_erase.mp hy).2,he.symm⟩
  have slack : ∀ x ∈ S \ T, ((S.erase x).image (dist x)).card ≤ l := by
    intro x hx
    obtain ⟨hxs,hxt⟩ := mem_sdiff.mp hx
    have hne : z ≠ x := fun he => hzs (he.symm ▸ hxs)
    have hmem : dist x z ∈ ((P.erase x).image (dist x)) := mem_image_of_mem _ (mem_erase.mpr ⟨hne,hz⟩)
    have hstrict : ((S.erase x).image (dist x)) ⊂ ((P.erase x).image (dist x)) :=
      (ssubset_iff_of_subset (pins_mono hsp x)).mpr
        ⟨_,hmem,fun h => hxt (mem_filter.mpr ⟨hxs,h⟩)⟩
    have hlt := card_lt_card hstrict
    have hle := hp x (hsp hxs)
    omega
  have hexact : ∀ x ∈ S \ T, ((S.filter (fun j₀ => ¬ ∃ k₀ ∈ S, x ^ 2 = j₀ * k₀))).card = 0 := by
    intro x hx
    have hcost := losses_cost hu (mem_sdiff.mp hx).1
    have hpin := slack x hx
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hmany
  have has := (mem_sdiff.mp ha).1
  have hbs := (mem_sdiff.mp hb).1
  have han := no_antipode hs hu has (slack a ha)
  exact regular_of_reflections hs hu has han
    (all_reflections hu loss han has hbs hab (hexact a ha) (hexact b hb))

private lemma trace_square {x : ℂ} (hx : x ≠ 0) : ((x^2) + (x^2)⁻¹) = ((x + x⁻¹))^2 - 2 := by
  rw [← inv_pow]
  linear_combination -2 * mul_inv_cancel₀ hx

open IntermediateField Polynomial in
private lemma trace_embedding {n : ℕ} (hn : Odd n) :
    ∃ (E : IntermediateField ℚ ℂ) (σ : E →+* ℂ),
    ∀ x : ℂ, x^n = 1 → ∃ t : E, E.val t = (x + x⁻¹) ∧ σ t = ((x + x⁻¹))^2 - 2 := by
  have hn0 : n ≠ 0 := by obtain ⟨k,hk⟩ := hn; omega
  let _ : NeZero n := ⟨hn0⟩
  let ζ := Complex.exp (2 * π * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn0
  have hζ₂ := hζ.pow_of_coprime 2 (Nat.coprime_two_left.mpr hn)
  have hι : IsIntegral ℚ ζ :=
    (integral_torsion (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn0,
      hζ.pow_eq_one⟩)).tower_top
  have hirr := cyclotomic.irreducible_rat (Nat.pos_of_ne_zero hn0)
  have hroot : ζ^2 ∈ (minpoly ℚ ζ).aroots ℂ := by
    refine mem_aroots.mpr ⟨minpoly.ne_zero hι, ?_⟩
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
      hζ₂.minpoly_eq_cyclotomic_of_irreducible hirr, minpoly.aeval]
  let E := IntermediateField.adjoin ℚ ({ζ} : Set ℂ)
  let ξ : E := AdjoinSimple.gen ℚ ζ
  let σ : E →+* ℂ :=
    ((algHomAdjoinIntegralEquiv ℚ hι).symm ⟨ζ^2,hroot⟩).toRingHom
  have hξ : E.val ξ = ζ := rfl
  have hσ : σ ξ = ζ^2 :=
    algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hι ⟨ζ^2,hroot⟩
  refine ⟨E,σ,?_⟩
  intro x hx
  obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
  refine ⟨((ξ^i) + (ξ^i)⁻¹), ?_, ?_⟩
  · simp only [map_add, map_inv₀, map_pow, hξ]
  · rw [← trace_square (pow_ne_zero i (hζ.ne_zero hn0))]
    rw [map_add, map_inv₀, map_pow, hσ, ← pow_mul, Nat.mul_comm, pow_mul]

/-- In the traces of odd-order roots of unity, three points on an affine
line of nonzero slope force the intercept to vanish. -/
theorem odd_trace_intercept {n : ℕ} (hn : Odd n) {A : Finset ℂ} (hA : 2 < A.card)
    {b c : ℂ} (hb : b ≠ 0)
    (h₁ : ∀ t ∈ A, ∃ x : ℂ, x^n = 1 ∧ (x + x⁻¹) = t)
    (h₂ : ∀ t ∈ A, ∃ x : ℂ, x^n = 1 ∧ (x + x⁻¹) = b*t+c) : c = 0 := by
  obtain ⟨E,σ,hs⟩ := trace_embedding hn
  have lift : ∀ t : ℂ, (∃ x : ℂ, x^n = 1 ∧ (x + x⁻¹) = t) →
      ∃ s : E, E.val s = t ∧ σ s = t^2-2 := by
    rintro _ ⟨x,hx,rfl⟩
    exact hs x hx
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp hA
  obtain ⟨a₁,ea₁,sa₁⟩ := lift _ (h₁ x hx)
  obtain ⟨a₂,ea₂,sa₂⟩ := lift _ (h₁ y hy)
  obtain ⟨a₃,ea₃,sa₃⟩ := lift _ (h₁ z hz)
  obtain ⟨b₁,eb₁,sb₁⟩ := lift _ (h₂ x hx)
  obtain ⟨b₂,eb₂,sb₂⟩ := lift _ (h₂ y hy)
  obtain ⟨b₃,eb₃,sb₃⟩ := lift _ (h₂ z hz)
  have hcol : (b₁-b₂)*(a₁-a₃) = (b₁-b₃)*(a₁-a₂) := by
    apply E.val.injective
    change E.val ((b₁-b₂)*(a₁-a₃)) = E.val ((b₁-b₃)*(a₁-a₂))
    simp only [map_mul, map_sub, ea₁, ea₂, ea₃, eb₁, eb₂, eb₃]
    ring
  have hsq := congrArg σ hcol
  simp only [map_mul, map_sub, sa₁, sa₂, sa₃, sb₁, sb₂, sb₃] at hsq
  have he : 2*b*(x-y)*(x-z)*(z-y)*c = 0 := by linear_combination hsq
  exact (mul_eq_zero.mp he).resolve_left (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb)
      (sub_ne_zero.mpr hxy)) (sub_ne_zero.mpr hxz)) (sub_ne_zero.mpr hyz.symm))

private lemma trace_chord {x y z w : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hw : w ≠ 0) (hz : z = w^2 * conj z) (hd : dist x z = dist x y) :
    ((x/y) + (x/y)⁻¹) = (z/w) * ((x/w) + (x/w)⁻¹) + (1 - (z/w)^2) := by
  have he : (x-z) * (x⁻¹-z/w^2) = (x-y) * (x⁻¹-y⁻¹) := by
    rw [inv_unit hx, inv_unit hy, (div_eq_iff (pow_ne_zero 2 hw)).mpr
      (hz.trans (mul_comm _ _)), ← map_sub, ← map_sub, Complex.mul_conj', Complex.mul_conj']
    rw [Complex.dist_eq, Complex.dist_eq] at hd
    rw [hd]
  have hx0 := unit_ne_zero hx
  have hy0 := unit_ne_zero hy
  rw [inv_div, inv_div]
  field_simp at he ⊢
  linear_combination he

private lemma trace_ne_one {x : ℂ} {n : ℕ} (hn : Odd n) (hx : x^n = 1) : (x + x⁻¹) ≠ 1 := by
  have hx0 : x ≠ 0 := by
    intro e
    obtain ⟨k,hk⟩ := hn
    rw [e, zero_pow (show n ≠ 0 by omega)] at hx
    exact zero_ne_one hx
  intro he
  field_simp at he
  have hc : x ^ 3 = -1 := by linear_combination (x+1) * he
  have ht := hn.neg_one_pow (α := ℂ)
  rw [← hc, ← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow] at ht
  rw [hc] at ht
  norm_num at ht

private lemma trace_pair {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0)
    (he : (x + x⁻¹) = (y + y⁻¹)) (hne : x ≠ y) : x*y = 1 := by
  field_simp at he
  have h : (x-y) * (x*y-1) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne))

private lemma many_traces {T : Finset ℂ} (ht : 4 < T.card)
    (hu : ∀ x ∈ T, ‖x‖ = 1) {w : ℂ} (hw : w ≠ 0) :
    2 < (T.image (fun x => ((x/w) + (x/w)⁻¹))).card := by
  classical
  let f := fun x => ((x/w) + (x/w)⁻¹)
  by_contra! h
  have hsmall : (T.image f).card ≤ 2 := h
  obtain ⟨d,_,hd⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun x (hx : x ∈ T) => mem_image_of_mem f hx)
    (show (T.image f).card * 2 < T.card by omega)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hd
  rw [mem_filter] at ha hb hc
  have ha0 := div_ne_zero (unit_ne_zero (hu a ha.1)) hw
  have h₁ := trace_pair ha0 (div_ne_zero (unit_ne_zero (hu b hb.1)) hw)
    (ha.2.trans hb.2.symm) (fun h => hab ((div_left_inj' hw).mp h))
  have h₂ := trace_pair ha0 (div_ne_zero (unit_ne_zero (hu c hc.1)) hw)
    (ha.2.trans hc.2.symm) (fun h => hac ((div_left_inj' hw).mp h))
  exact hbc ((div_left_inj' hw).mp (mul_left_cancel₀ ha0 (h₁.trans h₂.symm)))

open Polynomial in
private lemma mem_regular_of_power {S : Finset ℂ} {a z : ℂ} (ha : a ∈ S)
    (ha0 : a ≠ 0) (hreg : ∀ x ∈ S, ∀ y ∈ S, (x/y)^S.card = 1)
    (hz : (z/a)^S.card = 1) : z ∈ S := by
  classical
  have hn := card_pos.mpr (show S.Nonempty from ⟨a,ha⟩)
  let R := S.image fun x => x/a
  have hsub : R ⊆ nthRootsFinset S.card (1 : ℂ) := by
    apply image_subset_iff.mpr
    intro x hx
    exact (mem_nthRootsFinset hn _).mpr (hreg x hx a ha)
  have he : R = nthRootsFinset S.card (1 : ℂ) := by
    apply eq_of_subset_of_card_le hsub
    rw [(Complex.isPrimitiveRoot_exp _ hn.ne').card_nthRootsFinset]
    exact (card_image_of_injective S (f := fun x => x/a)
      (fun _ _ h => (div_left_inj' ha0).mp h)).ge
  have hmem : z/a ∈ R := he.symm ▸ (mem_nthRootsFinset hn _).mpr hz
  obtain ⟨x,hx,e⟩ := mem_image.mp hmem
  exact ((div_left_inj' ha0).mp e) ▸ hx

private lemma matched {S : Finset ℂ} {x z : ℂ} (hx : x ∈ (S.filter (fun x => dist x z ∈ ((S.erase x).image (dist x))))) :
    x ∈ S ∧ ∃ y ∈ S, dist x z = dist x y := by
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨y,hy,hd⟩ := mem_image.mp he
  exact ⟨hx,y,(mem_erase.mp hy).2,hd.symm⟩

private lemma exists_circle_axis {S : Finset ℂ} {l : ℕ} (hs : S.card = 2*l+1)
    (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hreg : ∀ x ∈ S, ∀ y ∈ S, (x/y)^S.card = 1) {z : ℂ}
    (hp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist z a = dist z b) :
    ∃ w ∈ S, z = w^2 * conj z := by
  obtain ⟨a,ha,b,hb,hne,hd⟩ := hp
  have ha0 := unit_ne_zero (hu a ha)
  let w := a*(b/a)^(l+1)
  have hr := hreg b hb a ha
  have hw : w ∈ S := by
    apply mem_regular_of_power ha ha0 hreg
    unfold w
    rw [mul_div_cancel_left₀ _ ha0, ← pow_mul, Nat.mul_comm, pow_mul, hr, one_pow]
  have hw2 : w^2 = a*b := by
    unfold w
    rw [mul_pow, ← pow_mul, show (l+1)*2 = S.card+1 by omega, pow_succ _ S.card, hr, one_mul]
    field_simp
  exact ⟨w,hw,by rw [hw2]; exact pair_product (hu a ha) (hu b hb) hne hd⟩

/-- An extra point with a repeated distance to an odd regular polygon can
match an original chord length at no more than four anchors. -/
theorem regular_matches_le_four {S : Finset ℂ} {l : ℕ} (hs : S.card = 2*l+1)
    (hu : ∀ x ∈ S, ‖x‖ = 1)
    (hreg : ∀ x ∈ S, ∀ y ∈ S, (x/y)^S.card = 1) {z : ℂ} (hz : z ∉ S)
    (hp : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ dist z a = dist z b) :
    ((S.filter (fun x => dist x z ∈ ((S.erase x).image (dist x))))).card ≤ 4 := by
  classical
  by_contra! hm
  have hn : Odd S.card := ⟨l,hs⟩
  obtain ⟨w,hw,haxis⟩ := exists_circle_axis hs hu hreg hp
  let T := (S.filter (fun x => dist x z ∈ ((S.erase x).image (dist x))))
  have hw0 := unit_ne_zero (hu w hw)
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < ((S.filter (fun x => dist x z ∈ ((S.erase x).image (dist x))))).card)
  obtain ⟨hx,y,hy,he⟩ := matched hx
  have hz0 : z ≠ 0 := by
    intro hz0
    apply trace_ne_one hn (hreg x hx y hy)
    simpa [hz0] using trace_chord (hu x hx) (hu y hy) hw0 haxis he
  have hA := many_traces hm (fun x hx => hu x (matched hx).1) hw0
  have hc : 1 - (z/w)^2 = 0 := by
    apply odd_trace_intercept hn hA (div_ne_zero hz0 hw0)
    · intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      exact ⟨j/w,hreg j (matched hj).1 w hw,rfl⟩
    · intro t ht
      obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
      obtain ⟨hj,k,hk,e⟩ := matched hj
      exact ⟨j/k,hreg j hj k hk,trace_chord (hu j hj) (hu k hk) hw0 haxis e⟩
  have hz1 : ‖z‖ = 1 := by
    have ha := congrArg norm (sub_eq_zero.mp hc)
    rw [norm_one, norm_pow, norm_div, hu w hw, div_one] at ha
    nlinarith [norm_nonneg z]
  have hne : z ≠ y := fun e => hz (e.symm ▸ hy)
  have hprod := centered_product (hu x hx) hz1 (hu y hy) hne he
  apply hz
  apply mem_regular_of_power hx (unit_ne_zero (hu x hx)) hreg
  have hx0 := unit_ne_zero (hu x hx)
  have hy0 := unit_ne_zero (hu y hy)
  rw [show z/x = x/y by field_simp; linear_combination -hprod]
  exact hreg x hx y hy

private lemma bisect_eq {x z w : ℂ} (hx : ‖x‖ = 1) (hd : dist x z = dist x w) :
    (conj w - conj z)*x^2 + (z*conj z - w*conj w)*x + (w-z) = 0 := by
  have he : (x-z)*(x⁻¹-conj z) = (x-w)*(x⁻¹-conj w) := by
    rw [inv_unit hx, ← map_sub, ← map_sub, Complex.mul_conj', Complex.mul_conj']
    rw [Complex.dist_eq,Complex.dist_eq] at hd
    rw [hd]
  have hx0 := unit_ne_zero hx
  field_simp at he
  linear_combination he

private lemma bisector_card_le_two {S : Finset ℂ} (hu : ∀ x ∈ S, ‖x‖ = 1)
    {z w : ℂ} (hzw : z ≠ w) :
    (S.filter (fun x => dist x z = dist x w)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,t,hx,hy,ht,hxy,hxt,hyt⟩ := two_lt_card_iff.mp h
  rw [mem_filter] at hx hy ht
  have hx' := bisect_eq (hu x hx.1) hx.2
  have hy' := bisect_eq (hu y hy.1) hy.2
  have ht' := bisect_eq (hu t ht.1) ht.2
  have he : (conj w - conj z)*(x-y)*(x-t)*(y-t) = 0 := by
    linear_combination (y-t)*hx' - (x-t)*hy' + (x-y)*ht'
  have hne : conj w ≠ conj z := fun e => hzw (starRingEnd ℂ |>.injective <| e.symm)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hne)
    (sub_ne_zero.mpr hxy)) (sub_ne_zero.mpr hxt)) (sub_ne_zero.mpr hyt)) he

private lemma regular_two_extras {S P : Finset ℂ} {l : ℕ} (hl : 5 ≤ l)
    (hs : S.card = 2*l+1) (hu : ∀ x ∈ S, ‖x‖ = 1) (hsp : S ⊆ P)
    (hsize : S.card + 2 ≤ P.card)
    (hreg : ∀ x ∈ S, ∀ y ∈ S, (x/y)^S.card = 1)
    (hp : ∀ x ∈ P, ((P.erase x).image (dist x)).card ≤ l+1) : False := by
  classical
  have htwo : 1 < (P \ S).card := by rw [card_sdiff_of_subset hsp]; omega
  obtain ⟨z,hz,w,hw,hzw⟩ := one_lt_card.mp htwo
  have hbound : ∀ v ∈ P \ S, ((S.filter (fun x => dist x v ∈ ((S.erase x).image (dist x))))).card ≤ 4 := by
    intro v hv
    obtain ⟨hvp,hvs⟩ := mem_sdiff.mp hv
    apply regular_matches_le_four hs hu hreg hvs
    have hsmall : ((P.erase v).image (dist v)).card < S.card := by have := hp v hvp; omega
    apply Finset.exists_ne_map_eq_of_card_lt_of_maps_to hsmall
    intro x hx
    exact mem_image_of_mem _ ((Finset.subset_erase.mpr ⟨hsp,hvs⟩) hx)
  let B := S.filter fun x => dist x z = dist x w
  have hsub : S ⊆ (S.filter (fun x => dist x z ∈ ((S.erase x).image (dist x)))) ∪ (S.filter (fun x => dist x w ∈ ((S.erase x).image (dist x)))) ∪ B := by
    intro x hx
    simp only [mem_union]
    by_cases hznew : dist x z ∈ ((S.erase x).image (dist x))
    · exact Or.inl (Or.inl (mem_filter.mpr ⟨hx,hznew⟩))
    have hmem : ∀ v ∈ P \ S, dist x v ∈ ((P.erase x).image (dist x)) := by
      intro v hv
      obtain ⟨hvp,hvs⟩ := mem_sdiff.mp hv
      exact mem_image_of_mem _ (mem_erase.mpr ⟨fun h => hvs (h.symm ▸ hx), hvp⟩)
    have he : insert (dist x z) (((S.erase x).image (dist x))) = ((P.erase x).image (dist x)) := by
      apply eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hmem z hz,pins_mono hsp x⟩)
      rw [card_insert_of_notMem hznew]
      have hcost := losses_cost hu hx
      have hsmall := hp x (hsp hx)
      omega
    have hwm := hmem w hw
    rw [← he,mem_insert] at hwm
    rcases hwm with e | e
    · exact Or.inr (mem_filter.mpr ⟨hx,e.symm⟩)
    · exact Or.inl (Or.inr (mem_filter.mpr ⟨hx,e⟩))
  have hb : B.card ≤ 2 := bisector_card_le_two hu hzw
  have htotal := (card_le_card hsub).trans (card_union_le _ _)
  have hunion := card_union_le ((S.filter (fun x => dist x z ∈ ((S.erase x).image (dist x))))) ((S.filter (fun x => dist x w ∈ ((S.erase x).image (dist x)))))
  have hz4 := hbound z hz
  have hw4 := hbound w hw
  omega

/-- Two or more extra points, one noncentral and off the unit circle,
force a pin with one more distance than half the odd core rounded up. -/
theorem off_circle_two_extras {S P : Finset ℂ} {l : ℕ} (hl : 5 ≤ l)
    (hs : S.card = 2*l+1) (hu : ∀ x ∈ S, ‖x‖ = 1) (hsp : S ⊆ P)
    (hsize : S.card + 2 ≤ P.card)
    {z : ℂ} (hz : z ∈ P) (hz0 : z ≠ 0) (hz1 : ‖z‖ ≠ 1) :
    ∃ x ∈ P, l+2 ≤ ((P.erase x).image (dist x)).card := by
  by_contra! h
  have hp : ∀ x ∈ P, ((P.erase x).image (dist x)).card ≤ l+1 := fun x hx => by have := h x hx; omega
  exact regular_two_extras hl hs hu hsp hsize
    (regular_core_of_small_pins hl hs hu hsp hz hz0 hz1 hp) hp

private lemma circle_with_center {P : Finset ℂ} {l : ℕ}
    (hsize : 2*l+4 ≤ P.card) (hu : ∀ x ∈ P.erase 0, ‖x‖ = 1)
    (hp : ∀ x ∈ P, ((P.erase x).image (dist x)).card ≤ l+1) : False := by
  classical
  let U := P.erase 0
  have hup : U ⊆ P := erase_subset _ _
  have hcard : P.card - 1 ≤ U.card := by
    by_cases h : 0 ∈ P
    · exact (card_erase_of_mem h).ge
    · unfold U
      rw [erase_eq_of_notMem h]
      omega
  have hsmall : ∀ x ∈ U, ((U.erase x).image (dist x)).card ≤ l+1 :=
    fun x hx => (card_le_card (pins_mono hup x)).trans (hp x (hup hx))
  have hcost : ∀ x ∈ U, U.card - 1 + ((U.filter (fun j₀ => ¬ ∃ k₀ ∈ U, x ^ 2 = j₀ * k₀))).card ≤ ((U.erase x).image (dist x)).card * 2 :=
    fun _ hx => losses_cost hu hx
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < U.card)
  have hs : U.card = 2*(l+1)+1 := by have := hcost x hx; have := hsmall x hx; omega
  have hzero : 0 ∈ P := by
    by_contra h
    unfold U at hs
    rw [erase_eq_of_notMem h] at hs
    omega
  have hloss : ∀ a ∈ U, ((U.filter (fun j₀ => ¬ ∃ k₀ ∈ U, a ^ 2 = j₀ * k₀))).card = 0 := by
    intro a ha
    have := hcost a ha
    have := hsmall a ha
    omega
  have hreg := regular_of_reflections hs hu hx (no_antipode hs hu hx (hsmall x hx)) hloss
  have he : ((U.erase x).image (dist x)) = ((P.erase x).image (dist x)) := by
    apply eq_of_subset_of_card_le (pins_mono hup x)
    have := hcost x hx
    have := hp x (hup hx)
    omega
  have hmem : dist x 0 ∈ ((U.erase x).image (dist x)) := by
    rw [he]
    exact mem_image_of_mem _ (mem_erase.mpr ⟨(unit_ne_zero (hu x hx)).symm,hzero⟩)
  obtain ⟨y,hy,hd⟩ := mem_image.mp hmem
  have hyu := (mem_erase.mp hy).2
  apply trace_ne_one (show Odd U.card from ⟨l+1,hs⟩) (hreg x hx y hyu)
  simpa using trace_chord (hu x hx) (hu y hyu) (one_ne_zero : (1:ℂ) ≠ 0) (by simp) hd.symm

/-- At least three extra points added to an odd circular core of at least
eleven members force the stated pinned-distance bound, without convexity. -/
theorem three_exceptions_unit {S P : Finset ℂ} {l : ℕ} (hl : 5 ≤ l)
    (hs : S.card = 2*l+1) (hu : ∀ x ∈ S, ‖x‖ = 1) (hsp : S ⊆ P)
    (hsize : S.card + 3 ≤ P.card) : ∃ x ∈ P, l+2 ≤ ((P.erase x).image (dist x)).card := by
  by_cases h : ∀ x ∈ P.erase 0, ‖x‖ = 1
  · by_contra! hsmall
    apply circle_with_center (l := l) (by omega) h
    intro x hx
    have := hsmall x hx
    omega
  · push Not at h
    obtain ⟨z,hz,hz1⟩ := h
    obtain ⟨hz0,hzp⟩ := mem_erase.mp hz
    exact off_circle_two_extras hl hs hu hsp (by omega) hzp hz0 hz1

private lemma pins_transfer {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (q : Fin n → ℂ) (r : ℝ) (hd : ∀ i j, dist (q i) (q j) = dist (p i) (p j) / r)
    (i : Fin n) : ((((univ.image q).erase (q i)).image (dist (q i)))).card ≤
      { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard := by
  classical
  let D := (univ.erase i).image fun j => dist (p i) (p j)
  have he : { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) } = (D : Set ℝ) := by
    ext d
    simp [D,eq_comm]
  rw [he,Set.ncard_coe_finset]
  suffices (((univ.image q).erase (q i)).image (dist (q i))) ⊆ D.image (fun d => d/r) from
    (card_le_card this).trans card_image_le
  intro d h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  obtain ⟨hne,hz⟩ := mem_erase.mp hz
  obtain ⟨j,_,rfl⟩ := mem_image.mp hz
  have hji : j ≠ i := fun e => hne (congrArg q e)
  rw [hd]
  exact mem_image_of_mem _ (mem_image_of_mem _ (mem_erase.mpr ⟨hji,mem_univ _⟩))

/-- In the Euclidean plane, an odd circular core of size `2*l+1 ≥ 11`
and at least three extra points give at least `l+2` distances at a pin.
Two extra points suffice if one is neither on the circle nor at its center. -/
theorem pinned_bound_of_core {l n : ℕ} (hl : 5 ≤ l) (hn : 2*l+3 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hcore : 2*l+1 ≤ (univ.filter (fun i => dist (p i) c = r)).card)
    (hextra : 2*l+4 ≤ n ∨ ∃ i, p i ≠ c ∧ dist (p i) c ≠ r) :
    ∃ i : Fin n, { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ l+2 := by
  classical
  obtain ⟨A,hsub,hcard⟩ := le_card_iff_exists_subset_card.mp hcore
  have hc : ∀ i ∈ A, dist (p i) c = r := fun _ hi => (mem_filter.mp (hsub hi)).2
  have hr : 0 < r := by
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < A.card by omega)
    rcases eq_or_ne (p i) c with h | h
    · have hne : p j ≠ c := fun e => hij (hp (h.trans e.symm))
      rw [← hc j hj]
      exact dist_pos.mpr hne
    · rw [← hc i hi]
      exact dist_pos.mpr h
  let e := Complex.orthonormalBasisOneI.repr.symm
  let q := fun i => e (p i - c) / (r : ℂ)
  have hq : ∀ i, ‖q i‖ = dist (p i) c / r := by
    intro i
    rw [show q i = e (p i - c) / (r : ℂ) from rfl, norm_div, e.norm_map,
      Complex.norm_of_nonneg hr.le, dist_eq_norm]
  have hd : ∀ i j, dist (q i) (q j) = dist (p i) (p j) / r := by
    intro i j
    simp only [q, div_sub_div_same, ← map_sub, sub_sub_sub_cancel_right,
      norm_div, e.norm_map, Complex.norm_of_nonneg hr.le, dist_eq_norm]
  have hi : Function.Injective q := by
    intro i j h
    have he := hd i j
    rw [h,dist_self] at he
    exact hp (dist_eq_zero.mp ((div_eq_zero_iff.mp he.symm).resolve_right hr.ne'))
  have hs : (A.image q).card = 2*l+1 := (card_image_of_injective A hi).trans hcard
  have hu : ∀ z ∈ A.image q, ‖z‖ = 1 := by
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    rw [hq,hc i hi',div_self hr.ne']
  have hsp : A.image q ⊆ univ.image q := image_mono _ (subset_univ _)
  have hsize : (univ.image q).card = n := by rw [card_image_of_injective _ hi]; simp
  obtain ⟨z,hz,hpin⟩ : ∃ z ∈ univ.image q, l+2 ≤ ((((univ.image q).erase z).image (dist z))).card := by
    rcases hextra with h | ⟨i,hic,hir⟩
    · exact three_exceptions_unit hl hs hu hsp (by omega)
    · have hz0 : q i ≠ 0 := norm_pos_iff.mp (by rw [hq]; exact div_pos (dist_pos.mpr hic) hr)
      have hz1 : ‖q i‖ ≠ 1 := by
        rw [hq]
        exact fun h => hir ((div_eq_one_iff_eq hr.ne').mp h)
      exact off_circle_two_extras hl hs hu hsp (by omega)
        (mem_image_of_mem q (mem_univ i)) hz0 hz1
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact ⟨i,hpin.trans (pins_transfer p q r hd i)⟩

/-- Erdős 982 with up to three exceptions to a circle for even n, or
four for odd n, for n ≥ 14 and without convexity. -/
theorem three_exceptions {n : ℕ} (hn : 14 ≤ n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (hp : Function.Injective p)
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hcore : 2*(n/2)-3 ≤ (univ.filter (fun i => dist (p i) c = r)).card) :
    ∃ i : Fin n, { d : ℝ | ∃ j : Fin n, j ≠ i ∧ d = dist (p i) (p j) }.ncard ≥ n/2 := by
  have h := pinned_bound_of_core (l := n/2-2) (by omega) (by omega) p hp c r
    (by omega) (Or.inl (by omega))
  rwa [show n/2-2+2 = n/2 by omega] at h

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1.CircleCore

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical
open OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1

/-- Each exterior vertex lies on a bisector of two rational vertices.
All vertices lie in a common real quadratic field.
Every group of at least two exterior vertices can be extended until
at most one remains, using three matches to the earlier targets. -/
def H1 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p →
  let A := univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
  let B := univ \ A
  A.card = m →
  (∀ z ∈ B, ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ dist (p z) (p i) = dist (p z) (p j)) →
  (∀ X ⊆ B, 2 ≤ X.card → X.card + 2 ≤ m →
    ∃ y ∈ B \ X, 2 < (A.filter (fun i ↦ dist (p i) (p y) ∈
      (A ∪ X).image (fun x ↦ dist (p i) (p x)))).card) →
  (∃ u : ℝ, (¬∃ r : ℚ, (r : ℝ) = u) ∧ (∃ q : ℚ, u^2 = (q : ℝ)) ∧
    ∀ z k, ∃ a b : ℚ, p z k = a+b*u) →
  ∃ i, m < (univ.image (fun j ↦ dist (p i) (p j))).card

def H2 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
  (∀ v, ∃ r : ℝ, 2 < ((univ.erase v).filter (fun j ↦ dist (p v) (p j) = r)).card) →
  let R := fun (i : Fin (2*m)) (Y : Finset (Fin (2*m))) ↦ Y.image (fun j ↦ dist (p i) (p j))
  let L := fun (S A B : Finset (Fin (2*m))) ↦ ∑ i ∈ S, (R i A ∩ R i B).card
  (∀ A B, Disjoint A B → A ∪ B = univ →
    4 * A.card * B.card + 2 * (2*m) ≤ 2 * L univ A B + (2*m)^2) →
  (∃ S, S.Nonempty ∧ 2 * (∑ i ∈ S, (R i S).card) ≤ S.card^2 ∧
    ∀ A B, Disjoint A B → A ∪ B = S → 0 < B.card → B.card ≤ A.card →
      let s := S.card
      let a := A.card
      let b := B.card
      4 * a * b + 2 * s ≤ 2 * L S A B + s^2 ∧
      2 * b * s^2 + a * b^2 * (s + 4) < 2 * s^2 * L S A B + s * b^3) →
  (∀ q : Fin (2*m) → ℝ², Function.Injective q → IsCcwConvexPolygon q →
    (∀ i x y, dist (p i) (p x) = dist (p i) (p y) → dist (q i) (q x) = dist (q i) (q y)) →
    (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = q i j)).card < m ∧
    ∀ c : ℝ², ∀ r : ℝ, (univ.filter (fun i ↦ dist (q i) c = r)).card ≤ 2*m-4) →
  ∃ i, m < (R i univ).card

/-- Every ordered triple of different vertices has nonzero signed area. -/
theorem nonzero_area {n : ℕ} {p : Fin n → ℝ²} (hc : IsCcwConvexPolygon p)
    {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (p i 0 - p j 0) * (p k 1 - p j 1) - (p i 1 - p j 1) * (p k 0 - p j 0) ≠ 0 := by
  have ordered {u v w : Fin n} (huv : u < v) (hvw : v < w) :
      (p u 0 - p v 0) * (p w 1 - p v 1) - (p u 1 - p v 1) * (p w 0 - p v 0) ≠ 0 := by
    have hs := hc huv hvw
    rw [E982C.sign_oangle_eq] at hs
    change SignType.sign ((p u 0 - p v 0) * (p w 1 - p v 1) -
      (p u 1 - p v 1) * (p w 0 - p v 0)) = 1 at hs
    intro h
    rw [h, sign_zero] at hs
    exact zero_ne_one hs
  intro h
  rcases lt_or_gt_of_ne hij with h₁ | h₁
  · rcases lt_or_gt_of_ne hjk with h₂ | h₂
    · exact ordered h₁ h₂ h
    rcases lt_or_gt_of_ne hik with h₃ | h₃
    · apply ordered h₃ h₂
      linear_combination -h
    apply ordered h₃ h₁
    linear_combination h
  rcases lt_or_gt_of_ne hik with h₂ | h₂
  · apply ordered h₁ h₂
    linear_combination -h
  rcases lt_or_gt_of_ne hjk with h₃ | h₃
  · apply ordered h₃ h₂
    linear_combination h
  apply ordered h₃ h₁
  linear_combination -h

theorem grid_reverse {x y : ℝ²} {t : ℝ}
    (hx : ∀ j, ∃ q : ℚ, x j - y j = t * q) :
    ∀ j, ∃ q : ℚ, y j - x j = t * q := by
  intro j
  obtain ⟨q, hq⟩ := hx j
  exact ⟨-q, by push_cast; linear_combination -hq⟩

theorem grid_compose {x y z : ℝ²} {t : ℝ}
    (hx : ∀ j, ∃ q : ℚ, x j - y j = t * q)
    (hy : ∀ j, ∃ q : ℚ, y j - z j = t * q) :
    ∀ j, ∃ q : ℚ, x j - z j = t * q := by
  intro j
  obtain ⟨q, hq⟩ := hx j
  obtain ⟨r, hr⟩ := hy j
  exact ⟨q+r, by push_cast; linear_combination hq + hr⟩

/-- Two rational pins on a bisector force a rational chord direction. -/
theorem rational_direction {a b x y : ℝ²}
    (ha : ∀ j, ∃ q : ℚ, (q : ℝ) = a j)
    (hb : ∀ j, ∃ q : ℚ, (q : ℝ) = b j)
    (hab : a ≠ b) (hxy : x ≠ y)
    (ea : dist a x = dist a y) (eb : dist b x = dist b y) :
    ∃ t : ℝ, t ≠ 0 ∧ ∀ j, ∃ q : ℚ, x j - y j = t * q := by
  obtain ⟨a₀, ha₀⟩ := ha 0
  obtain ⟨a₁, ha₁⟩ := ha 1
  obtain ⟨b₀, hb₀⟩ := hb 0
  obtain ⟨b₁, hb₁⟩ := hb 1
  have h₀ : (a 0-b 0)*(x 0-y 0) + (a 1-b 1)*(x 1-y 1) = 0 := by
    have e₁ := congrArg (fun r : ℝ ↦ r^2) ea
    have e₂ := congrArg (fun r : ℝ ↦ r^2) eb
    rw [dist_sq_coord, dist_sq_coord] at e₁ e₂
    linear_combination -e₁/2 + e₂/2
  have hne : ∀ t : ℝ, (∀ j, ∃ q : ℚ, x j - y j = t * q) → t ≠ 0 := by
    rintro t ht rfl
    apply hxy
    ext j
    obtain ⟨q, hq⟩ := ht j
    exact sub_eq_zero.mp (by simpa using hq)
  by_cases hn : a 0 - b 0 = 0
  · have hm : a 1 - b 1 ≠ 0 := by
      intro hm
      apply hab
      ext j
      fin_cases j
      · exact sub_eq_zero.mp hn
      · exact sub_eq_zero.mp hm
    rw [hn, zero_mul, zero_add] at h₀
    have he := (mul_eq_zero.mp h₀).resolve_left hm
    have h : ∀ j, ∃ q : ℚ, x j - y j = (x 0 - y 0) * q := by
      intro j
      fin_cases j
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simpa using he⟩
    exact ⟨_, hne _ h, h⟩
  let t := (x 1 - y 1) / (a 0 - b 0)
  have h : ∀ j, ∃ q : ℚ, x j - y j = t * q := by
    intro j
    fin_cases j
    · refine ⟨b₁ - a₁, ?_⟩
      push_cast
      rw [hb₁, ha₁]
      dsimp [t]
      field_simp
      linear_combination h₀
    · refine ⟨a₀ - b₀, ?_⟩
      push_cast
      rw [ha₀, hb₀]
      exact (div_mul_cancel₀ _ hn).symm
  exact ⟨t, hne _ h, h⟩

/-- Two rational-direction lines through different grid points intersect in
the grid, provided the three points are not collinear. -/
theorem grid_intersection {x y z : ℝ²} {t : ℝ}
    (ht : t ≠ 0) (hxy : ∀ j, ∃ q : ℚ, x j - y j = t * q)
    (hx : ∃ s : ℝ, s ≠ 0 ∧ ∀ j, ∃ q : ℚ, x j - z j = s * q)
    (hy : ∃ s : ℝ, s ≠ 0 ∧ ∀ j, ∃ q : ℚ, y j - z j = s * q)
    (hd : (x 0 - z 0)*(y 1 - z 1) - (x 1 - z 1)*(y 0 - z 0) ≠ 0) :
    ∀ j, ∃ q : ℚ, z j - x j = t * q := by
  obtain ⟨s, _, hs⟩ := hx
  obtain ⟨r, _, hr⟩ := hy
  choose X hX using hs
  choose Y hY using hr
  choose D hD using hxy
  have coeff (j : Fin 2) :
      2 * (X j : ℝ) * (s/t) + 2 * ((Y j : ℝ)) * (-(r/t)) = ((2*D j : ℚ) : ℝ) := by
    push_cast
    field_simp
    linear_combination -hX j + hY j + hD j
  have hdet : (X 0 : ℝ) * Y 1 - (Y 0 : ℝ) * X 1 ≠ 0 := by
    intro h
    apply hd
    rw [hX, hX, hY, hY]
    linear_combination s * r * h
  obtain ⟨⟨u, hu⟩, _⟩ := solve_two_lines hdet (coeff 0) (coeff 1)
  apply grid_reverse
  intro j
  refine ⟨u * X j, ?_⟩
  push_cast
  rw [hX, hu, ← mul_assoc, mul_div_cancel₀ _ ht]

/-- In a translated and scaled rational grid, the circumcenter of any
noncollinear triple is a point of the same grid. -/
theorem grid_center {x y z a : ℝ²} {t : ℝ} (ht : t ≠ 0)
    (hx : ∀ j, ∃ q : ℚ, x j - y j = t * q)
    (hz : ∀ j, ∃ q : ℚ, z j - y j = t * q)
    (hd : (x 0 - y 0)*(z 1 - y 1) - (x 1 - y 1)*(z 0 - y 0) ≠ 0)
    (ex : dist a x = dist a y) (ez : dist a z = dist a y) :
    ∀ j, ∃ q : ℚ, a j - y j = t * q := by
  choose X hX using hx
  choose Z hZ using hz
  have hdet : (X 0 : ℝ) * Z 1 - (X 1 : ℝ) * Z 0 ≠ 0 := by
    intro h
    apply hd
    rw [hX, hX, hZ, hZ]
    linear_combination t ^ 2 * h
  have line (v : ℝ²) (V : Fin 2 → ℚ) (hv : ∀ j, v j - y j = t * V j)
      (he : dist a v = dist a y) :
      2 * (V 0 : ℝ) * ((a 0-y 0) / t) + 2 * (V 1 : ℝ) * ((a 1-y 1) / t) =
        ((V 0 ^ 2 + V 1 ^ 2 : ℚ) : ℝ) := by
    have h := congrArg (fun r : ℝ ↦ r^2) he
    rw [dist_sq_coord, dist_sq_coord, sub_eq_iff_eq_add.mp (hv 0),
      sub_eq_iff_eq_add.mp (hv 1)] at h
    push_cast
    field_simp
    apply mul_left_cancel₀ ht
    linear_combination -h
  have he := solve_two_lines hdet (line x X hX ex) (line z Z hZ ez)
  have hu (j : Fin 2) : ∃ q : ℚ, (q : ℝ) = (a j - y j)/t := by
    fin_cases j
    · exact he.1
    · exact he.2
  intro j
  obtain ⟨q, hq⟩ := hu j
  exact ⟨q, by rw [hq, mul_div_cancel₀ _ ht]⟩

/-- Two nonzero scales whose rational multiples have a nonzero common
element determine the same one-dimensional rational subspace. -/
theorem scale_transfer {t s a b : ℝ} (ha : a ≠ 0)
    (hat : ∃ q : ℚ, a = t*q) (has : ∃ q : ℚ, a = s*q) (hbs : ∃ q : ℚ, b = s*q) :
    ∃ q : ℚ, b = t*q := by
  obtain ⟨u, hu⟩ := hat
  obtain ⟨v, hv⟩ := has
  obtain ⟨w, hw⟩ := hbs
  have hv0 : (v : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hv
    exact ha hv
  refine ⟨u / v * w, ?_⟩
  push_cast
  rw [← mul_assoc, ← mul_div_assoc, ← hu, hv, mul_div_cancel_right₀ _ hv0, hw]

theorem scale_diff {t a b c : ℝ} (ha : ∃ q : ℚ, a - c = t*q)
    (hb : ∃ q : ℚ, b - c = t*q) : ∃ q : ℚ, a - b = t*q := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  exact ⟨u-v, by push_cast; linear_combination hu - hv⟩

theorem scale_neg {t a b : ℝ} (ha : ∃ q : ℚ, a - b = t*q) :
    ∃ q : ℚ, b - a = t*q := by
  obtain ⟨u, hu⟩ := ha
  exact ⟨-u, by push_cast; linear_combination -hu⟩

/-- A scaled rational displacement and a single value of the squared
distance difference determine its residue at all rational pins. -/
theorem profile_at {x y a b : ℝ²} {t : ℝ}
    (ha : ∀ j, ∃ q : ℚ, (q : ℝ) = a j)
    (hb : ∀ j, ∃ q : ℚ, (q : ℝ) = b j)
    (hxy : ∀ j, ∃ q : ℚ, x j - y j = t*q)
    (he : ∃ q : ℚ, dist a x ^ 2 - dist a y ^ 2 = t*q) :
    ∃ q : ℚ, dist b x ^ 2 - dist b y ^ 2 = t*q := by
  choose X hX using hxy
  choose A hA using ha
  choose B hB using hb
  obtain ⟨u, hu⟩ := he
  refine ⟨u + 2*(A 0 - B 0)*X 0 + 2*(A 1 - B 1)*X 1, ?_⟩
  push_cast
  rw [hA, hB, hA, hB]
  simp only [dist_sq_coord] at hu ⊢
  linear_combination hu + 2*(a 0-b 0)*hX 0 + 2*(a 1-b 1)*hX 1

/-- Three noncollinear rational pins with a common scale force the
coordinate differences to share that scale. -/
theorem profile_grid {x y a b c : ℝ²} {t : ℝ} (ht : t ≠ 0)
    (ha : ∀ j, ∃ q : ℚ, (q : ℝ) = a j)
    (hb : ∀ j, ∃ q : ℚ, (q : ℝ) = b j)
    (hc : ∀ j, ∃ q : ℚ, (q : ℝ) = c j)
    (hdet : (a 0-b 0)*(c 1-b 1) - (a 1-b 1)*(c 0-b 0) ≠ 0)
    (ea : ∃ q : ℚ, dist a x ^ 2 - dist a y ^ 2 = t*q)
    (eb : ∃ q : ℚ, dist b x ^ 2 - dist b y ^ 2 = t*q)
    (ec : ∃ q : ℚ, dist c x ^ 2 - dist c y ^ 2 = t*q) :
    ∀ j, ∃ q : ℚ, x j - y j = t*q := by
  choose A hA using ha
  choose B hB using hb
  choose C hC using hc
  obtain ⟨u, hu⟩ := ea
  obtain ⟨v, hv⟩ := eb
  obtain ⟨w, hw⟩ := ec
  simp only [dist_sq_coord] at hu hv hw
  have h := solve_two_lines (u := (x 0-y 0)/t) (v := (x 1-y 1)/t)
    (a := A 0-B 0) (b := A 1-B 1) (c := C 0-B 0) (d := C 1-B 1) (e := v-u) (f := v-w)
    (by push_cast; simpa only [hA, hB, hC] using hdet)
    (by push_cast; simp only [hA, hB]; field_simp; linear_combination hv - hu)
    (by push_cast; simp only [hB, hC]; field_simp; linear_combination hv - hw)
  have hrat (j : Fin 2) : ∃ q : ℚ, (q : ℝ) = (x j-y j)/t := by
    fin_cases j
    · exact h.1
    · exact h.2
  intro j
  obtain ⟨q, hq⟩ := hrat j
  exact ⟨q, by rw [hq, mul_div_cancel₀ _ ht]⟩

theorem profile_grid_set {n : ℕ} (p : Fin n → ℝ²) (hc : IsCcwConvexPolygon p)
    (A : Finset (Fin n)) (ha : 3 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {x y : Fin n} {t : ℝ} (ht : t ≠ 0)
    (he : ∀ i ∈ A, ∃ q : ℚ, dist (p i) (p x) ^ 2 - dist (p i) (p y) ^ 2 = t*q) :
    ∀ j, ∃ q : ℚ, p x j - p y j = t*q := by
  obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := two_lt_card_iff.mp ha
  exact profile_grid ht (hr a ha) (hr b hb) (hr c hc') (nonzero_area hc hab hac hbc)
    (he a ha) (he b hb) (he c hc')

/-- Agreement of the two squared-distance profiles at a rational pin,
after both profiles have been compared to a third one, either forces a
common scale or puts the third target on the very same radius. -/
theorem profile_tie {ι : Type} (A : Finset ι) (d : ι → ι → ℝ)
    {i x y z : ι} (hi : i ∈ A) (he : d i x = d i y)
    (hnx : 0 ≤ d i x) (hnz : 0 ≤ d i z)
    (hx : ∃ t : ℝ, t ≠ 0 ∧ ∀ k ∈ A, ∃ q : ℚ, (d k x)^2 - (d k z)^2 = t*q)
    (hy : ∃ t : ℝ, t ≠ 0 ∧ ∀ k ∈ A, ∃ q : ℚ, (d k y)^2 - (d k z)^2 = t*q) :
    (∃ t : ℝ, t ≠ 0 ∧ ∀ k ∈ A, ∃ q : ℚ, (d k x)^2 - (d k y)^2 = t*q) ∨
      d i z = d i x := by
  obtain ⟨t, ht, hxt⟩ := hx
  obtain ⟨s, _, hys⟩ := hy
  by_cases hn : (d i x)^2 - (d i z)^2 = 0
  · right
    nlinarith
  have hcommon : ∃ q : ℚ, (d i x)^2 - (d i z)^2 = s*q := he.symm ▸ hys i hi
  exact Or.inl ⟨t, ht, fun k hk ↦ scale_diff (hxt k hk)
    (scale_transfer hn (hxt i hi) hcommon (hys k hk))⟩

section
variable {ι : Type}

/-- In a radius class, join two targets if their pair can be used to
pay for a repetition. A graph of diameter at most two on a nonempty
class of size k has at least k-1 edges. -/
theorem shell_budget (T : Finset ι) (P : ι → ι → Prop)
    (hs : ∀ x y, P x y ↔ P y x)
    (hd : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → P x y ∨ ∃ z ∈ T, P x z ∧ P y z) :
    2 * T.card ≤ (∑ x ∈ T, (T.filter (P x)).card) + 2 := by
  have easy (h : ∀ x ∈ T, 2 ≤ (T.filter (P x)).card) :
      2 * T.card ≤ (∑ x ∈ T, (T.filter (P x)).card) + 2 := by
    have hh := sum_le_sum h
    rw [sum_const, smul_eq_mul, mul_comm] at hh
    omega
  by_cases hall : ∀ x ∈ T, 2 ≤ (T.filter (P x)).card
  · exact easy hall
  push Not at hall
  obtain ⟨x, hx, hsmall⟩ := hall
  by_cases hcard : T.card ≤ 1
  · omega
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (lt_of_not_ge hcard) x
  have hne : (T.filter (P x)).Nonempty := by
    rcases hd x hx y hy hyx.symm with h | ⟨z, hz, hz'⟩
    · exact ⟨y, mem_filter.mpr ⟨hy, h⟩⟩
    · exact ⟨z, mem_filter.mpr ⟨hz, hz'.1⟩⟩
  obtain ⟨z, hz⟩ := hne
  have hzT := (mem_filter.mp hz).1
  have hone : (T.filter (P x)).card ≤ 1 := by omega
  have unique {w : ι} (hw : w ∈ T) (hp : P x w) : w = z :=
    card_le_one.mp hone w (mem_filter.mpr ⟨hw, hp⟩) z hz
  have star (w : ι) (hw : w ∈ T.erase z) : P w z := by
    obtain ⟨hwz, hwT⟩ := mem_erase.mp hw
    by_cases hwx : w = x
    · rw [hwx]
      exact (mem_filter.mp hz).2
    rcases hd x hx w hwT (Ne.symm hwx) with h | ⟨v, hv, hxv, hwv⟩
    · exact False.elim (hwz (unique hwT h))
    · rwa [← unique hv hxv]
  have hhigh := card_le_card (show T.erase z ⊆ T.filter (P z) by
    intro w hw
    exact mem_filter.mpr ⟨(mem_erase.mp hw).2, (hs w z).mp (star w hw)⟩)
  have hlow := sum_le_sum (s := T.erase z) fun w hw ↦ show 1 ≤ (T.filter (P w)).card from
    card_pos.mpr ⟨z, mem_filter.mpr ⟨hzT, star w hw⟩⟩
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hzT] at hlow
  rw [card_erase_of_mem hzT] at hhigh
  rw [← sum_erase_add _ _ hzT]
  omega

/-- A vertex weight dominating the degrees of its neighbors has total
weight at least the degree sum. Each unordered edge gets the two
charges w(x)/d(x) and w(y)/d(y), whose sum is at least two. -/
theorem neighbor_budget (R : Finset ι) (G : ι → ι → Prop) (W : ι → ℕ)
    (hs : ∀ x y, G x y ↔ G y x)
    (hdom : ∀ x ∈ R, ∀ y ∈ R, G x y → (R.filter (G y)).card ≤ W x) :
    (∑ x ∈ R, (R.filter (G x)).card) ≤ ∑ x ∈ R, W x := by
  let d := fun x ↦ (R.filter (G x)).card
  let w := fun x ↦ (W x : ℚ) / d x
  have hedge (x : ι) (hx : x ∈ R) (y : ι) (hy : y ∈ R.filter (G x)) :
      (2 : ℚ) ≤ w x + w y := by
    obtain ⟨hyR, hxy⟩ := mem_filter.mp hy
    have hyx := (hs x y).mp hxy
    have hxpos : 0 < (d x : ℚ) := by
      exact_mod_cast (show 0 < d x from card_pos.mpr ⟨y, hy⟩)
    have hypos : 0 < (d y : ℚ) := by
      exact_mod_cast (show 0 < d y from card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hyx⟩⟩)
    have hu : (d y : ℚ) ≤ W x := by exact_mod_cast hdom x hx y hyR hxy
    have hv : (d x : ℚ) ≤ W y := by exact_mod_cast hdom y hyR x hx hyx
    unfold w
    field_simp
    nlinarith only [sq_nonneg ((d x : ℚ) - d y), mul_le_mul_of_nonneg_right hu hypos.le,
      mul_le_mul_of_nonneg_right hv hxpos.le]
  have hswap : (∑ x ∈ R, ∑ y ∈ R.filter (G x), w y) =
      ∑ x ∈ R, ∑ _y ∈ R.filter (G x), w x := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hs y x]
  have hcharge (x : ι) (_ : x ∈ R) : (∑ _y ∈ R.filter (G x), w x) ≤ (W x : ℚ) := by
    rw [sum_const, nsmul_eq_mul]
    change (d x : ℚ) * ((W x : ℚ) / d x) ≤ W x
    by_cases hd : (d x : ℚ) = 0
    · simp [hd]
    rw [mul_div_cancel₀ _ hd]
  have he := sum_le_sum (s := R) fun x hx ↦ sum_le_sum (hedge x hx)
  simp only [sum_add_distrib] at he
  rw [hswap] at he
  have htwice : (∑ x ∈ R, ∑ _y ∈ R.filter (G x), (2 : ℚ)) =
      (∑ x ∈ R, (d x : ℚ)) * 2 := by simp only [sum_const, nsmul_eq_mul, ← sum_mul, d]
  rw [htwice] at he
  have hh : (∑ x ∈ R, (d x : ℚ)) ≤ ∑ x ∈ R, (W x : ℚ) := by
    linarith only [he, sum_le_sum hcharge]
  exact_mod_cast hh

/-- Sum of the allowed pair and extra-witness budgets. -/
theorem graph_budget [DecidableEq ι] (R : Finset ι) (G P : ι → ι → Prop) {u : ℕ} (hu : 1 ≤ u)
    (hs : ∀ x y, G x y ↔ G y x) (hi : ∀ x, ¬P x x)
    (hp : ∀ x y z, y ∈ R → G x y → G y z → P x z → G x z)
    (hbook : ∀ x ∈ R, ∀ y ∈ R, G x y →
      ((R.filter (G x)) ∩ (R.filter (G y))).card + 2 ≤ u) :
    (∑ x ∈ R, (R.filter (P x)).card) + (∑ x ∈ R, (R.filter (G x)).card) +
      2 * R.card ≤ R.card * (R.card + u) := by
  let W := fun x ↦ R.card + u - ((R.filter (P x)).card + 2)
  have hbound (x : ι) (hx : x ∈ R) : (R.filter (P x)).card + 2 ≤ R.card + u := by
    have hh := card_le_card (show R.filter (P x) ⊆ R.erase x by
      intro y hy
      obtain ⟨hy, hxy⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨fun h ↦ hi x (h ▸ hxy), hy⟩)
    rw [card_erase_of_mem hx] at hh
    have := card_pos.mpr ⟨_, hx⟩
    omega
  have hdom (x : ι) (hx : x ∈ R) (y : ι) (hy : y ∈ R) (hxy : G x y) :
      (R.filter (G y)).card ≤ W x := by
    have hsub : R.filter (P x) ∩ R.filter (G y) ⊆ R.filter (G x) ∩ R.filter (G y) := by
      intro z hz
      obtain ⟨hxp, hyg⟩ := mem_inter.mp hz
      obtain ⟨hzR, hxz⟩ := mem_filter.mp hxp
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hzR, hp x y z hy hxy (mem_filter.mp hyg).2 hxz⟩, hyg⟩
    have hint := card_le_card hsub
    have hbase := hbook x hx y hy hxy
    have hun := card_le_card (union_subset (filter_subset (P x) R) (filter_subset (G y) R))
    have he := card_union_add_card_inter (R.filter (P x)) (R.filter (G y))
    unfold W
    omega
  have hcharge := neighbor_budget R G W hs hdom
  have hsum := sum_le_sum (s := R) fun x hx ↦
    (Nat.sub_add_cancel (hbound x hx)).le
  change (∑ x ∈ R, (W x + ((R.filter (P x)).card + 2))) ≤ _ at hsum
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hsum
  linarith only [hcharge, hsum]

end

section
variable {ι : Type}

theorem residual_pin (f : ι → ℝ) (R : Finset ι) (P : ι → ι → Prop)
    (hs : ∀ x y, P x y ↔ P y x)
    (hd : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → f x = f y →
      P x y ∨ ∃ z ∈ R, f z = f x ∧ P x z ∧ P y z) :
    2 * R.card ≤
      (∑ x ∈ R, (R.filter (fun y ↦ f x = f y ∧ P x y)).card) + 2 * (R.image f).card := by
  let T := fun r ↦ R.filter (fun x ↦ f x = r)
  let w := fun x ↦ (R.filter (fun y ↦ f x = f y ∧ P x y)).card
  have hr (r : ℝ) (_ : r ∈ R.image f) : 2 * (T r).card ≤ (∑ x ∈ T r, w x) + 2 := by
    have he (x : ι) (hx : x ∈ T r) : ((T r).filter (P x)).card = w x := by
      apply congrArg Finset.card
      unfold T
      rw [filter_filter]
      apply filter_congr
      intro y _
      rw [(mem_filter.mp hx).2, show f y = r ↔ r = f y from eq_comm]
    rw [← sum_congr rfl he]
    apply shell_budget (T r) P hs
    intro x hx y hy hxy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    rcases hd x hx y hy hxy (ex.trans ey.symm) with h | ⟨z, hz, ez, hzx, hzy⟩
    · exact Or.inl h
    · exact Or.inr ⟨z, mem_filter.mpr ⟨hz, ez.trans ex⟩, hzx, hzy⟩
  have hm : ∀ x ∈ R, f x ∈ R.image f := fun _ h ↦ mem_image_of_mem f h
  have hh := sum_le_sum hr
  have hc : (∑ r ∈ R.image f, (T r).card) = R.card := (card_eq_sum_card_fiberwise hm).symm
  have hw : (∑ r ∈ R.image f, ∑ x ∈ T r, w x) = ∑ x ∈ R, w x :=
    sum_fiberwise_of_maps_to hm w
  rw [← mul_sum, hc, sum_add_distrib, hw, sum_const, smul_eq_mul, mul_comm _ 2] at hh
  exact hh

/-- Sum a local diameter-two certificate over the pins. Each edge of P
is used at most once, plus one further use for a rational bisector. -/
theorem residual_bound [DecidableEq ι] (A R : Finset ι) (d : ι → ι → ℝ) (G : ι → ι → Prop)
    {u : ℕ} (hu : 1 ≤ u) (hs : ∀ x y, G x y ↔ G y x) (hi : ∀ x, ¬G x x)
    (hbook : ∀ x ∈ R, ∀ y ∈ R, G x y →
      ((R.filter (G x)) ∩ (R.filter (G y))).card + 2 ≤ u)
    (hq : ∀ x y, x ≠ y → (A.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (hone : ∀ x y, x ≠ y → 1 < (A.filter (fun i ↦ d i x = d i y)).card → G x y)
    (hclose : ∀ i ∈ A, ∀ x y z, x ≠ y → d i x = d i y → G x z → G y z →
      G x y ∨ d i z = d i x) :
    2 * A.card * R.card + 2 * R.card ≤
      R.card * (R.card + u) + 2 * (∑ i ∈ A, (R.image (d i)).card) := by
  let P := fun x y ↦ x ≠ y ∧ (G x y ∨ ¬∃ z ∈ R, G x z ∧ G y z)
  let _ : DecidableRel P := fun x y ↦ Classical.propDecidable (P x y)
  have hsub {x y : ι} (h : G x y) : P x y := ⟨fun hxy ↦ hi x (hxy ▸ h), Or.inl h⟩
  have hp {x y : ι} (h : P x y) : P y x := by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with hg | hn
    · exact Or.inl ((hs _ _).mp hg)
    · exact Or.inr (fun ⟨z, hz, hyz, hxz⟩ ↦ hn ⟨z, hz, hxz, hyz⟩)
  have hb := graph_budget R G P hu hs (fun x h ↦ h.1 rfl)
    (fun x y z hy hxy hyz hxz ↦ hxz.2.resolve_right
      (fun h ↦ h ⟨y, hy, hxy, (hs _ _).mp hyz⟩)) hbook
  have hpin (i : ι) (hiA : i ∈ A) := residual_pin (d i) R P (fun _ _ ↦ ⟨hp, hp⟩) (by
    intro x _ y _ hxy he
    by_cases h : ∃ z ∈ R, G x z ∧ G y z
    · obtain ⟨z, hz, hxz, hyz⟩ := h
      rcases hclose i hiA x y z hxy he hxz hyz with hg | hz'
      · exact Or.inl (hsub hg)
      · exact Or.inr ⟨z, hz, hz', hsub hxz, hsub hyz⟩
    · exact Or.inl ⟨hxy, Or.inr h⟩)
  have hrow (x : ι) (_ : x ∈ R) :
      (∑ i ∈ A, (R.filter (fun y ↦ d i x = d i y ∧ P x y)).card) ≤
        (R.filter (P x)).card + (R.filter (G x)).card := by
    have hcol (y : ι) (_ : y ∈ R) :
        (A.filter (fun i ↦ d i x = d i y ∧ P x y)).card ≤
          (if P x y then 1 else 0) + (if G x y then 1 else 0) := by
      by_cases h : P x y
      · simp only [h, and_true, if_true]
        split
        next => exact hq _ _ h.1
        next hnot => exact le_of_not_gt (fun hm ↦ hnot (hone _ _ h.1 hm))
      · simp [h]
    have hc := sum_le_sum hcol
    simp only [card_filter, sum_add_distrib] at hc ⊢
    rw [sum_comm]
    exact hc
  have ht := sum_le_sum hpin
  have he := sum_le_sum hrow
  rw [sum_comm, sum_add_distrib] at he
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at ht
  have hcount := ht.trans (Nat.add_le_add_right he _)
  linarith only [hcount, hb]

end

/-- Sum of the numbers of distinct radii from the rational pins to a
remainder R. The only parameter is a bound u for the sizes of subsets
with all their squared-distance differences in one rational line tℚ. -/
theorem outside_count {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A R : Finset (Fin n)) (ha : 3 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {u : ℕ} (hu : 1 ≤ u)
    (hmax : ∀ S ⊆ R, ∀ x : Fin n, ∀ t : ℝ, t ≠ 0 →
      (∀ y ∈ S, ∀ i ∈ A, ∃ q : ℚ, dist (p i) (p y) ^ 2 - dist (p i) (p x) ^ 2 = t*q) →
      S.card ≤ u) :
    2 * A.card * R.card + 2 * R.card ≤
      R.card * (R.card + u) + 2 * (∑ i ∈ A, (R.image (fun j ↦ dist (p i) (p j))).card) := by
  let d := fun i j ↦ dist (p i) (p j)
  let M := fun (t : ℝ) (x y : Fin n) ↦ ∀ i ∈ A, ∃ q : ℚ, (d i x)^2 - (d i y)^2 = t*q
  let G := fun x y ↦ x ≠ y ∧ ∃ t : ℝ, t ≠ 0 ∧ M t x y
  let _ : DecidableRel G := fun x y ↦ Classical.propDecidable (G x y)
  have hrev {x y : Fin n} (h : G x y) : G y x := by
    obtain ⟨hne, t, ht, hm⟩ := h
    exact ⟨hne.symm, t, ht, fun i hi ↦ scale_neg (hm i hi)⟩
  have hi (x : Fin n) : ¬G x x := fun h ↦ h.1 rfl
  have hbook (x : Fin n) (hx : x ∈ R) (y : Fin n) (hy : y ∈ R) (hxy : G x y) :
      ((R.filter (G x)) ∩ (R.filter (G y))).card + 2 ≤ u := by
    obtain ⟨hne, t, ht, hmt⟩ := hxy
    let I := R.filter (G x) ∩ R.filter (G y)
    have hxI : x ∉ I := fun h ↦ hi x (mem_filter.mp (mem_inter.mp h).1).2
    have hyI : y ∉ I := fun h ↦ hi y (mem_filter.mp (mem_inter.mp h).2).2
    have hsub : insert x (insert y I) ⊆ R :=
      insert_subset hx (insert_subset hy ((inter_subset_left).trans (filter_subset _ _)))
    have hh : ∀ z ∈ insert x (insert y I), M t z x := by
      intro z hz
      rcases mem_insert.mp hz with hzx | hz
      · rw [hzx]
        exact fun _ _ ↦ ⟨0, by simp⟩
      rcases mem_insert.mp hz with hzy | hz
      · rw [hzy]
        exact fun i hi ↦ scale_neg (hmt i hi)
      obtain ⟨hzx, hzy⟩ := mem_inter.mp hz
      obtain ⟨hxz, s, hs, hms⟩ := (mem_filter.mp hzx).2
      obtain ⟨hyz, r, hr', hmr⟩ := (mem_filter.mp hzy).2
      have hxt := profile_grid_set p hc A ha hr ht hmt
      have hxs := profile_grid_set p hc A ha hr hs hms
      have hyr := profile_grid_set p hc A ha hr hr' hmr
      have hzt := grid_intersection ht hxt ⟨s, hs, hxs⟩ ⟨r, hr', hyr⟩
        (nonzero_area hc hxz hne hyz.symm)
      have hn : ∃ j, p x j - p z j ≠ 0 := by
        by_contra! h
        exact hp.ne hxz (by ext j; exact sub_eq_zero.mp (h j))
      obtain ⟨j, hj⟩ := hn
      intro i hi
      exact scale_neg (scale_transfer hj (grid_reverse hzt j) (hxs j) (hms i hi))
    have he := hmax _ hsub x t ht hh
    rw [card_insert_of_notMem (by simp [hne, hxI]), card_insert_of_notMem hyI] at he
    exact he
  have hq (x y : Fin n) (hxy : x ≠ y) : (A.filter (fun i ↦ d i x = d i y)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ A))).trans (bisector_bound p hp hc x y hxy)
  have hone (x y : Fin n) (hxy : x ≠ y)
      (hbig : 1 < (A.filter (fun i ↦ d i x = d i y)).card) : G x y := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hbig
    rw [mem_filter] at hi hj
    obtain ⟨t, ht, hgrid⟩ := rational_direction (hr i hi.1) (hr j hj.1)
      (hp.ne hij) (hp.ne hxy) hi.2 hj.2
    have he : ∃ q : ℚ, (d i x)^2 - (d i y)^2 = t*q := ⟨0, by simp [hi.2]⟩
    exact ⟨hxy, t, ht, fun k hk ↦ profile_at (hr i hi.1) (hr k hk) hgrid he⟩
  apply residual_bound A R d G hu (fun _ _ ↦ ⟨hrev, hrev⟩) hi hbook hq hone
  intro i hiA x y z hxy he hxz hyz
  exact (profile_tie A d hiA he dist_nonneg dist_nonneg hxz.2 hyz.2).imp_left
    (fun h ↦ ⟨hxy, h⟩)

/-- A target outside a maximal profile grid can share a radius with it
at no more than two rational pins, even if a different grid point is
used at each pin. -/
theorem grid_hits {n : ℕ} (p : Fin n → ℝ²) (hc : IsCcwConvexPolygon p)
    (A U : Finset (Fin n)) (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {v : Fin n} {t : ℝ} (ht : t ≠ 0)
    (hgrid : ∀ y ∈ U, ∀ i ∈ A, ∃ q : ℚ,
      dist (p i) (p y) ^ 2 - dist (p i) (p v) ^ 2 = t*q)
    {x : Fin n} (hout : ¬∀ i ∈ A, ∃ q : ℚ,
      dist (p i) (p x) ^ 2 - dist (p i) (p v) ^ 2 = t*q) :
    (A.filter (fun i ↦ dist (p i) (p x) ∈ U.image (fun y ↦ dist (p i) (p y)))).card ≤ 2 := by
  let F := A.filter (fun i ↦ dist (p i) (p x) ∈ U.image (fun y ↦ dist (p i) (p y)))
  have hres (i : Fin n) (hi : i ∈ F) : ∃ q : ℚ,
      dist (p i) (p x) ^ 2 - dist (p i) (p v) ^ 2 = t*q := by
    obtain ⟨hi, hix⟩ := mem_filter.mp hi
    obtain ⟨y, hy, he⟩ := mem_image.mp hix
    rw [← he]
    exact hgrid y hy i hi
  by_contra! hmany
  have hsub : F ⊆ A := filter_subset _ _
  have hxy := profile_grid_set p hc F hmany (fun i hi ↦ hr i (hsub hi)) ht hres
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < F.card from lt_trans (by decide : 0 < 2) hmany)
  exact hout (fun k hk ↦ profile_at (hr i (hsub hi)) (hr k hk) hxy (hres i hi))

/-- In a translated rational grid with irrational scale t, a squared
distance to a grid point lies in t²ℚ. Two such distances differing by
an element of tℚ are equal. -/
theorem equal_grid_radii {x y c : ℝ²} {t : ℝ} (ht : t ≠ 0)
    (hc : ∀ j, ∃ q : ℚ, (q : ℝ) = c j)
    (hx : ¬∀ j, ∃ q : ℚ, (q : ℝ) = x j)
    (hxc : ∀ j, ∃ q : ℚ, x j - c j = t*q)
    (hyc : ∀ j, ∃ q : ℚ, y j - c j = t*q)
    (he : ∃ q : ℚ, dist c x ^ 2 - dist c y ^ 2 = t*q) :
    dist c x = dist c y := by
  have hsq (z : ℝ²) (hz : ∀ j, ∃ q : ℚ, z j - c j = t*q) :
      ∃ q : ℚ, dist c z ^ 2 = t^2*q := by
    choose Z hZ using grid_reverse hz
    refine ⟨Z 0 ^ 2 + Z 1 ^ 2, ?_⟩
    rw [dist_sq_coord, hZ, hZ]
    push_cast
    ring
  obtain ⟨u, hu⟩ := hsq x hxc
  obtain ⟨v, hv⟩ := hsq y hyc
  obtain ⟨w, hw⟩ := he
  by_contra hne
  have huv : (u : ℝ) - v ≠ 0 := by
    intro heq
    rw [sub_eq_zero.mp heq] at hu
    exact hne (by nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := y)])
  have hrat : ((w/(u-v) : ℚ) : ℝ) = t := by
    push_cast
    apply (div_eq_iff huv).mpr
    apply mul_left_cancel₀ ht
    linear_combination -hw + hu - hv
  apply hx
  intro j
  obtain ⟨a, ha⟩ := hc j
  obtain ⟨r, hr⟩ := hxc j
  refine ⟨a + w/(u-v)*r, ?_⟩
  rw [Rat.cast_add, Rat.cast_mul, hrat, ha, ← hr]
  ring

/-- A triple equidistant from a rational pin forces the entire profile
grid of irrational targets onto that same circle. -/
theorem profile_circle {n : ℕ} (p : Fin n → ℝ²) (hc : IsCcwConvexPolygon p)
    (A U : Finset (Fin n)) (ha : 3 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ U, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {v : Fin n} {t : ℝ} (ht : t ≠ 0)
    (hgrid : ∀ y ∈ U, ∀ i ∈ A, ∃ q : ℚ,
      dist (p i) (p y) ^ 2 - dist (p i) (p v) ^ 2 = t*q)
    {c : Fin n} (hcA : c ∈ A) {r : ℝ}
    (hbig : 2 < (U.filter (fun x ↦ dist (p c) (p x) = r)).card) :
    (∀ x ∈ U, dist (p c) (p x) = r) ∧ (¬∃ z : ℚ, (z : ℝ) = t) := by
  have hcoord (x y : Fin n) (hx : x ∈ U) (hy : y ∈ U) :
      ∀ j, ∃ q : ℚ, p x j - p y j = t*q :=
    profile_grid_set p hc A ha hr ht (fun i hi ↦ scale_diff (hgrid x hx i hi) (hgrid y hy i hi))
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := two_lt_card_iff.mp hbig
  rw [mem_filter] at ha hb hd
  have hcb := grid_center ht (hcoord a b ha.1 hb.1) (hcoord d b hd.1 hb.1)
    (nonzero_area hc hab had hbd) (ha.2.trans hb.2.symm) (hd.2.trans hb.2.symm)
  refine ⟨?_, ?_⟩
  swap
  ·
    rintro ⟨z, hz⟩
    apply ho b hb.1
    intro j
    obtain ⟨u, hu⟩ := hr c hcA j
    obtain ⟨v, hv⟩ := grid_reverse hcb j
    exact ⟨u+z*v, by rw [Rat.cast_add, Rat.cast_mul, hu, hz, ← hv]; ring⟩
  intro x hx
  have hxc := grid_compose (hcoord x b hx hb.1) (grid_reverse hcb)
  exact (equal_grid_radii ht (hr c hcA) (ho x hx) hxc (grid_reverse hcb)
    (scale_diff (hgrid x hx c hcA) (hgrid b hb.1 c hcA))).trans hb.2

/-- In the centered case the center has already used one witness
for every pair, leaving at most one over all the other rational pins. -/
theorem centered_count {ι : Type} [Fintype ι] [DecidableEq ι] (A U : Finset ι)
    (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    {c : ι} (hc : c ∈ A) {r : ℝ} (hon : ∀ x ∈ U, d c x = r)
    (hu : U.Nonempty) :
    2 * A.card * U.card + 2 ≤ 2 * (∑ i ∈ A, (U.image (d i)).card) + U.card^2 + U.card := by
  let E := fun i ↦ ∑ x ∈ U, (U.filter (fun y ↦ d i x = d i y)).card
  have hcent : E c = U.card^2 := by
    have hrow (x : ι) (hx : x ∈ U) : (U.filter (fun y ↦ d c x = d c y)).card = U.card := by
      rw [filter_eq_self.mpr (fun y hy ↦ (hon x hx).trans (hon y hy).symm)]
    rw [show E c = ∑ _x ∈ U, U.card from sum_congr rfl hrow]
    simp [pow_two]
  have he : (∑ i ∈ A, E i) + 2 * U.card ≤ A.card * U.card + 2 * U.card^2 :=
    collisions d hq A U
  have hm := (moments d (A.erase c) U 1 1).1
  have ht : (∑ i ∈ A.erase c, (U.image (d i)).card) + 1 ≤ ∑ i ∈ A, (U.image (d i)).card := by
    rw [← sum_erase_add _ _ hc]
    exact Nat.add_le_add_left (card_pos.mpr (hu.image _)) _
  have hpos := card_pos.mpr ⟨_, hc⟩
  have hcard : (A.erase c).card + 1 = A.card := by rw [card_erase_of_mem hc]; omega
  rw [← sum_erase_add _ _ hc, hcent] at he
  change 3 * (A.erase c).card * U.card ≤
    (∑ i ∈ A.erase c, E i) + 2 * (∑ i ∈ A.erase c, (U.image (d i)).card) at hm
  linarith only [he, hm, ht, congrArg (· * U.card) hcard]

/-- Sum, over exterior targets, the at most two rational pins at which
the target can reuse a radius already present inside the rational set. -/
theorem old_hits {n : ℕ} (p : Fin n → ℝ²) (hc : IsCcwConvexPolygon p)
    (A X : Finset (Fin n)) (ha : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hx : ∀ x ∈ X, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p x j) :
    let d := fun i j ↦ dist (p i) (p j)
    (∑ i ∈ A, (X.filter (fun x ↦ d i x ∈ A.image (d i))).card) ≤ 2*X.card := by
  intro d
  have hrow (x : Fin n) (h : x ∈ X) :
      (A.filter (fun i ↦ d i x ∈ A.image (d i))).card ≤ 2 := by
    refine (card_le_card ?_).trans (outsider_quota hc A ha (hx x h))
    intro i hi
    obtain ⟨hi, hix⟩ := mem_filter.mp hi
    obtain ⟨y, hy, he⟩ := mem_image.mp hix
    choose u hu using ha i hi
    choose v hv using ha y hy
    refine mem_filter.mpr ⟨hi, (u 0-v 0)^2 + (u 1-v 1)^2, ?_⟩
    change (↑((u 0-v 0)^2 + (u 1-v 1)^2 : ℚ) : ℝ) = (d i x)^2
    rw [← he]
    push_cast
    rw [hu, hu, hv, hv, dist_sq_coord]
  have hs := sum_le_sum hrow
  simp only [card_filter, sum_const, smul_eq_mul] at hs ⊢
  rw [sum_comm, mul_comm 2]
  exact hs

/-- Exact difference between counting the two images separately and
counting the image of their union, with a fixed set of pins. -/
theorem image_budget {ι : Type} [DecidableEq ι] (A U R : Finset ι) (d : ι → ι → ℝ) :
    (∑ i ∈ A, ((U ∪ R).image (d i)).card) +
      (∑ i ∈ A, (U.image (d i) ∩ R.image (d i)).card) =
      (∑ i ∈ A, (U.image (d i)).card) + ∑ i ∈ A, (R.image (d i)).card := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by rw [image_union, card_union_add_card_inter]

/-- At most two hits with either earlier set give a combined loss of
at most four radii per remaining target. -/
theorem mix_budget {ι : Type} [DecidableEq ι] (A U R : Finset ι) (d : ι → ι → ℝ)
    (ha : (∑ i ∈ A, (R.filter (fun x ↦ d i x ∈ A.image (d i))).card) ≤ 2*R.card)
    (hu : ∀ x ∈ R, (A.filter (fun i ↦ d i x ∈ U.image (d i))).card ≤ 2) :
    (∑ i ∈ A, ((A ∪ U).image (d i)).card) + (∑ i ∈ A, (R.image (d i)).card) ≤
      (∑ i ∈ A, ((A ∪ U ∪ R).image (d i)).card) + 4*R.card := by
  have hh : (∑ i ∈ A, (R.filter (fun x ↦ d i x ∈ U.image (d i))).card) ≤ 2*R.card := by
    have hs := sum_le_sum hu
    simp only [card_filter, sum_const, smul_eq_mul] at hs ⊢
    rw [sum_comm, mul_comm 2]
    exact hs
  have hrow (i : ι) (_ : i ∈ A) :
      (((A ∪ U).image (d i)) ∩ R.image (d i)).card ≤
        (R.filter (fun x ↦ d i x ∈ A.image (d i))).card +
        (R.filter (fun x ↦ d i x ∈ U.image (d i))).card := by
    let V := R.filter (fun x ↦ d i x ∈ A.image (d i))
    let W := R.filter (fun x ↦ d i x ∈ U.image (d i))
    refine (card_le_card (t := (V ∪ W).image (d i)) ?_).trans
      (card_image_le.trans (card_union_le V W))
    intro r hr
    rw [image_union] at hr
    obtain ⟨hl, hr⟩ := mem_inter.mp hr
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    apply mem_image_of_mem
    exact mem_union.mpr ((mem_union.mp hl).imp (fun h ↦ mem_filter.mpr ⟨hx,h⟩)
      (fun h ↦ mem_filter.mpr ⟨hx,h⟩))
  have hs := sum_le_sum hrow
  rw [sum_add_distrib] at hs
  rw [← image_budget]
  omega

/-- If each radius has at most two targets in U, count the unmatched
targets in pairs and the old radii at their actual multiplicities. -/
theorem pair_pin {ι : Type} [DecidableEq ι] (A U : Finset ι) (f : ι → ℝ)
    (hpin : ∀ r : ℝ, (U.filter (fun x ↦ f x = r)).card ≤ 2) :
    2 * (A.image f).card + U.card ≤
      2 * ((A ∪ U).image f).card + (U.filter (fun x ↦ f x ∈ A.image f)).card := by
  let V := U.filter (fun x ↦ f x ∉ A.image f)
  have hV : V ⊆ U := filter_subset _ _
  have hsum : V.card ≤ 2 * (V.image f).card := by
    have hs := sum_le_sum (s := V.image f) fun r _ ↦
      (card_le_card (filter_subset_filter (fun x ↦ f x = r) hV)).trans (hpin r)
    rw [← card_eq_sum_card_fiberwise (fun _ hx ↦ mem_image_of_mem f hx), sum_const,
      smul_eq_mul, mul_comm] at hs
    exact hs
  have hd : Disjoint (A.image f) (V.image f) := by
    apply disjoint_left.mpr
    intro r hr h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hx).2 hr
  have hsub := card_le_card (image_mono f (union_subset_union (Subset.refl A) hV))
  rw [image_union, card_union_of_disjoint hd] at hsub
  have hc : (U.filter (fun x ↦ f x ∈ A.image f)).card + V.card = U.card :=
    card_filter_add_card_filter_not _
  omega

/-- Squared distances in the rational part are rational. If differences
of the squared distances to U lie in tℚ for an irrational t, there can
be at most one common radius per pin. -/
theorem irrational_scale_overlap {n : ℕ} (p : Fin n → ℝ²) (A U : Finset (Fin n))
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {v : Fin n} {t : ℝ} (ht : ¬∃ z : ℚ, (z : ℝ) = t)
    (hgrid : ∀ y ∈ U, ∀ i ∈ A, ∃ q : ℚ,
      dist (p i) (p y) ^ 2 - dist (p i) (p v) ^ 2 = t*q) :
    let d := fun i j ↦ dist (p i) (p j)
    (∑ i ∈ A, (A.image (d i) ∩ U.image (d i)).card) ≤ A.card := by
  intro d
  have hrow (i : Fin n) (hi : i ∈ A) :
      (A.image (d i) ∩ U.image (d i)).card ≤ 1 := by
    have hradius (r : ℝ) (h : r ∈ A.image (d i)) : ∃ q : ℚ, (q : ℝ) = r^2 := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h
      choose X hX using hr x hx
      choose I hI using hr i hi
      refine ⟨(I 0-X 0)^2 + (I 1-X 1)^2, ?_⟩
      unfold d
      push_cast
      rw [hX, hX, hI, hI, dist_sq_coord]
    apply card_le_one.mpr
    intro r hr s hs
    obtain ⟨hr, hr'⟩ := mem_inter.mp hr
    obtain ⟨hs, hs'⟩ := mem_inter.mp hs
    obtain ⟨a, ha⟩ := hradius r hr
    obtain ⟨b, hb⟩ := hradius s hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs'
    obtain ⟨q, hq⟩ := scale_diff (hgrid x hx i hi) (hgrid y hy i hi)
    change (d i x)^2 - (d i y)^2 = t*q at hq
    by_cases hz : (q : ℝ) = 0
    · rw [hz, mul_zero] at hq
      have hx0 : 0 ≤ d i x := dist_nonneg
      have hy0 : 0 ≤ d i y := dist_nonneg
      nlinarith
    exfalso
    exact ht ⟨(a-b)/q, by
      push_cast
      rw [ha, hb, hq, mul_div_cancel_right₀ _ hz]⟩
  simpa only [sum_const, smul_eq_mul, mul_one] using sum_le_sum hrow

/-- Count a maximal profile grid against the rational pins. Either
each radius has at most two targets, or one pin sees the whole grid
at one radius and each other pin can spend at most one coincidence
per pair over all the other pins. -/
theorem grid_bound {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A U : Finset (Fin n))
    (ha : 3 ≤ A.card) (hu : 2 ≤ U.card) (hasize : U.card + 1 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ U, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {v : Fin n} {t : ℝ} (ht : t ≠ 0)
    (hgrid : ∀ y ∈ U, ∀ i ∈ A, ∃ q : ℚ,
      dist (p i) (p y) ^ 2 - dist (p i) (p v) ^ 2 = t*q) :
    let d := fun i j ↦ dist (p i) (p j)
    2 * (∑ i ∈ A, (A.image (d i)).card) + A.card * U.card ≤
      2 * (∑ i ∈ A, ((A ∪ U).image (d i)).card) + 2 * U.card := by
  intro d
  by_cases hsmall : ∀ i ∈ A, ∀ r : ℝ, (U.filter (fun x ↦ d i x = r)).card ≤ 2
  · have hh := sum_le_sum (s := A) fun i hi ↦ pair_pin A U (d i) (hsmall i hi)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hh
    exact hh.trans (Nat.add_le_add_left (old_hits p hc A U hr ho) _)
  push Not at hsmall
  obtain ⟨c, hcA, r, hbig⟩ := hsmall
  obtain ⟨hon, hirr⟩ := profile_circle p hc A U ha hr ho ht hgrid hcA hbig
  have hm := centered_count A U d (bisector_bound p hp hc) hcA hon (card_pos.mp (by omega))
  have hl := irrational_scale_overlap p A U hr hirr hgrid
  have he := image_budget A A U d
  have harith : U.card^2 + 2*A.card ≤ A.card*U.card + U.card + 2 := by
    zify at hu hasize ⊢
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hasize)]
  linarith only [hm, hl, he, harith]

/-- For an odd number of vertices the permitted image size, counted
twice, loses an extra unit at each pin. For an even number strict
majority already means that the sizes differ by at least two. -/
theorem parity_cost {a b k e : ℕ} (h1 : b+1 ≤ a) (h2 : b+2 ≤ a+e)
    (hk : k ≤ b) :
    2*b + 2 + k*(b+2) ≤ a*(k+2) + a*e := by
  linarith only [h1, Nat.mul_le_mul_left k h2,
    Nat.mul_le_mul_right e (hk.trans (show b ≤ a by omega))]

/-- Use the collision estimate for the largest grid until that grid
exceeds the rest by two. Beyond this point, use the two-per-radius
estimate including its centered exception. -/
theorem majority_cost {a u r e : ℕ} (h1 : u+r+1 ≤ a) (h2 : u+r+2 ≤ a+e)
    (hu : 2 ≤ u)
    (hcol : a*(u+r+2) + a*e ≤ 2*u^2 + 2*u + r*(r+min u r+6))
    (hpair : a*(r+2) + a*e ≤ 2*u + r*(r+min u r+6)) : False := by
  by_cases h : u ≤ r
  · rw [min_eq_left h] at hcol
    have hh := (parity_cost h1 h2 (le_refl _)).trans hcol
    zify at hu h hh
    linarith only [hh, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  have hre : r ≤ u := by omega
  rw [min_eq_right hre] at hcol hpair
  by_cases he : u = r+1
  · have hh := (parity_cost h1 h2 (le_refl _)).trans hcol
    rw [he] at hh
    linarith only [hh]
  have hr : r+2 ≤ u := by omega
  have hh := (parity_cost h1 h2 (Nat.le_add_left r u)).trans hpair
  linarith only [hh, Nat.mul_le_mul_left r hr]

/-- Choose a largest set of target profiles with a common scale,
and decompose all nonrational targets into this grid and the rest. -/
theorem largest_grid {ι : Type} [DecidableEq ι] (A B : Finset ι) (d : ι → ι → ℝ)
    (hb : B.Nonempty) :
    ∃ U ⊆ B, ∃ v : ι, ∃ t : ℝ, t ≠ 0 ∧
      (∀ y ∈ U, ∀ i ∈ A, ∃ q : ℚ, (d i y)^2 - (d i v)^2 = t*q) ∧
      (∀ y ∈ B \ U, ¬∀ i ∈ A, ∃ q : ℚ, (d i y)^2 - (d i v)^2 = t*q) ∧
      (∀ S ⊆ B, ∀ x : ι, ∀ s : ℝ, s ≠ 0 →
        (∀ y ∈ S, ∀ i ∈ A, ∃ q : ℚ, (d i y)^2 - (d i x)^2 = s*q) →
        S.card ≤ U.card) := by
  let F := B.powerset.filter fun S ↦ ∃ x : ι, ∃ s : ℝ, s ≠ 0 ∧
    ∀ y ∈ S, ∀ i ∈ A, ∃ q : ℚ, (d i y)^2 - (d i x)^2 = s*q
  obtain ⟨x, hx⟩ := hb
  have hF : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), x, 1, one_ne_zero, ?_⟩⟩
    simp
  obtain ⟨U, hU, hmax⟩ := exists_max_image F Finset.card hF
  obtain ⟨hU, v, t, ht, hgrid⟩ := mem_filter.mp hU
  have hsub := mem_powerset.mp hU
  refine ⟨U, hsub, v, t, ht, hgrid, ?_, ?_⟩
  · intro y hy he
    obtain ⟨hyB, hyU⟩ := mem_sdiff.mp hy
    have hh := hmax (insert y U) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hyB hsub), v, t, ht, by
        intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · exact he
        exact hgrid z hz⟩)
    rw [card_insert_of_notMem hyU] at hh
    omega
  · intro S hS x s hs h
    exact hmax S (mem_filter.mpr ⟨mem_powerset.mpr hS,x,s,hs,h⟩)

/-- A strict majority of rational vertices suffices in every size.
The pin can be taken from this majority. -/
theorem majority : ∀ n : ℕ, 3 ≤ n → ∀ p : Fin n → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  n < 2*(univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card →
  ∃ i, (∀ j, ∃ r : ℚ, (r : ℝ) = p i j) ∧
    n < 2*(univ.image (fun j ↦ dist (p i) (p j))).card := by
  intro n hn p hp hc hfrac
  let d := fun i j ↦ dist (p i) (p j)
  let rat := fun i ↦ ∀ j, ∃ q : ℚ, (q : ℝ) = p i j
  let A := univ.filter rat
  let B := univ \ A
  have hd : Disjoint A B := sdiff_disjoint.symm
  have hab : A ∪ B = univ := union_sdiff_of_subset (subset_univ A)
  have hn' : n = A.card + B.card := by
    rw [← card_union_of_disjoint hd, hab, card_univ, Fintype.card_fin]
  change n < 2*A.card at hfrac
  have ha : 2 ≤ A.card := by omega
  have h1 : B.card + 1 ≤ A.card := by omega
  have h2 : B.card + 2 ≤ A.card + n%2 := by omega
  have hr : ∀ i ∈ A, rat i := fun _ h ↦ (mem_filter.mp h).2
  have ho : ∀ i ∈ B, ¬rat i := fun i h hi ↦
    (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ i, hi⟩)
  by_contra! h
  have hpin (i : Fin n) (hi : i ∈ A) :
      2 * (univ.image (d i)).card ≤ n := h i (hr i hi)
  have hb : 2 ≤ B.card := by
    by_contra! hsmall
    have hbad := rational_obstruction p hp hc A B hd hab ha hr ho hpin
    interval_cases B.card <;> simp_all only [Nat.mul_zero, zero_mul] <;> omega
  have ha3 : 3 ≤ A.card := by omega
  have hbad : 2 * (∑ i ∈ A, (univ.image (d i)).card) + A.card * (n%2) ≤
      A.card * (A.card + B.card) := by
    have hh := sum_le_sum (s := A) fun i hi ↦
      show 2 * (univ.image (d i)).card + n%2 ≤ n from by have := hpin i hi; omega
    rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, sum_const, smul_eq_mul] at hh
    rwa [← hn']
  have hbase := rational_sum_on p hp hc A ha hr
  obtain ⟨U, hU, v, t, ht, hgrid, hout, hmax⟩ := largest_grid A B d (card_pos.mp (by omega))
  have hu : 2 ≤ U.card := by
    by_contra! hsmall
    have houtside := outside_count p hp hc A B ha3 hr (u := 2) (by decide)
      (fun S hS x s hs h ↦ (hmax S hS x s hs h).trans (by omega))
    have hmix := image_budget A A B d
    rw [hab] at hmix
    have hover := overlap_bound hc A B hr ho
    have hcost := parity_cost h1 h2 (le_refl _)
    linarith only [hbad, hbase, houtside, hmix, hover, hcost]
  let R := B \ U
  have hR : R ⊆ B := sdiff_subset
  have hcard : B.card = U.card + R.card := by
    rw [← card_union_of_disjoint (show Disjoint U R from sdiff_disjoint.symm),
      union_sdiff_of_subset hU]
  have houtside : 2 * A.card * R.card + 2 * R.card ≤
      R.card * (R.card + min U.card R.card) + 2 * (∑ i ∈ A, (R.image (d i)).card) := by
    by_cases hn : R.Nonempty
    · have hpos := card_pos.mpr hn
      exact outside_count p hp hc A R ha3 hr (by omega) (fun S hS x s hs h ↦
        le_min (hmax S (hS.trans hR) x s hs h) (card_le_card hS))
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  have hmix := mix_budget A U R d (old_hits p hc A R hr (fun i hi ↦ ho i (hR hi)))
    (fun x hx ↦ grid_hits p hc A U hr ht hgrid (hout x hx))
  rw [union_assoc, union_sdiff_of_subset hU, hab] at hmix
  have hoU : ∀ i ∈ U, ¬rat i := fun i hi ↦ ho i (hU hi)
  have hpair := grid_bound p hp hc A U ha3 hu (by omega) hr hoU ht hgrid
  have hcol := basic_count d (bisector_bound p hp hc) A U
  have hover := overlap_bound hc A U hr hoU
  have himg := image_budget A A U d
  rw [hcard] at h1 h2 hbad
  apply majority_cost h1 h2 hu
  · linarith only [hbad, hbase, houtside, hmix, hcol, hover, himg]
  · linarith only [hbad, hbase, houtside, hmix, hpair]

/-- The geometric form of the strict-majority theorem, in either orientation
and counting only distances to other vertices. -/
theorem rational_pin_majority {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsConvexPolygon p)
    (hfrac : n < 2*(univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card) :
    ∃ i, (∀ j, ∃ r : ℚ, (r : ℝ) = p i j) ∧
      n/2 ≤ {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard := by
  have : NeZero n := ⟨by omega⟩
  rcases hc with hcc | hcw
  · obtain ⟨i, hi, h⟩ := majority n hn p hp hcc hfrac
    have hdiag := diagonal_count p hp i
    exact ⟨i, hi, by omega⟩
  let Q := fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j
  have he : (univ.filter (fun i ↦ Q (-i))).card = (univ.filter Q).card := by
    rw [card_filter, card_filter]
    exact Equiv.sum_comp (Equiv.neg (Fin n)) (fun i ↦ if Q i then 1 else 0)
  have hf : n < 2*(univ.filter (fun i ↦ Q (-i))).card := by rw [he]; exact hfrac
  obtain ⟨i, hi, hh⟩ := majority n hn (fun j ↦ p (-j)) (hp.comp neg_injective) hcw hf
  have hsub : (univ.image (fun j ↦ dist (p (-i)) (p (-j)))) ⊆
      univ.image (fun j ↦ dist (p (-i)) (p j)) := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := mem_image.mp hr
    exact mem_image_of_mem _ (mem_univ (-j))
  have hdiag := diagonal_count p hp (-i)
  have hle := card_le_card hsub
  exact ⟨-i, hi, by omega⟩

/-- Upper bounds on the number of old radii can be counted either
by individual targets or by distinct radii. -/
theorem reuse {ι : Type} [DecidableEq ι] (A D B : Finset ι) (d : ι → ι → ℝ)
    {k : ℕ} (h : ∀ x ∈ B, (A.filter (fun i ↦ d i x ∈ D.image (d i))).card ≤ k) :
    (∑ i ∈ A, (B.filter (fun x ↦ d i x ∈ D.image (d i))).card) ≤ k*B.card ∧
    (∑ i ∈ A, (D.image (d i)).card) + (∑ i ∈ A, (B.image (d i)).card) ≤
      (∑ i ∈ A, ((D ∪ B).image (d i)).card) + k*B.card := by
  have hh : (∑ i ∈ A, (B.filter (fun x ↦ d i x ∈ D.image (d i))).card) ≤ k*B.card := by
    have hs := sum_le_sum h
    simp only [card_filter, sum_const, smul_eq_mul] at hs ⊢
    rw [sum_comm, mul_comm k]
    exact hs
  refine ⟨hh, ?_⟩
  rw [← image_budget]
  apply Nat.add_le_add_left
  refine le_trans (sum_le_sum ?_) hh
  intro i _
  refine (card_le_card (t := (B.filter (fun x ↦ d i x ∈ D.image (d i))).image (d i)) ?_).trans
    card_image_le
  intro r hr
  obtain ⟨hD, hB⟩ := mem_inter.mp hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hB
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,hD⟩)

/-- The collision bound alone handles a smaller group. -/
theorem small_group {ι : Type} [DecidableEq ι] [Fintype ι] (A D B : Finset ι)
    (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (h : ∀ x ∈ B, (A.filter (fun i ↦ d i x ∈ D.image (d i))).card ≤ 2) :
    (∑ i ∈ A, (D.image (d i)).card) + A.card*B.card ≤
      (∑ i ∈ A, ((D ∪ B).image (d i)).card) + B.card^2 + B.card := by
  linarith only [(reuse A D B d h).2, basic_count d hq A B]

/-- A large profile grid pays for the repeated radii by pairing targets
or by the one pin that is the center of the grid. -/
theorem group_arithmetic {a u r D T s : ℕ} (hu : 2 ≤ u) (ha : u+r+2 ≤ a)
    (hs : u+r+3 ≤ a ∨ u+r ≤ s+2)
    (hcol : 2*D + 2*a*(u+r) ≤ 2*T + 2*u^2 + 2*u + r*(r+min u r+6))
    (hpair : 2*D + a*u + 2*a*r ≤ 2*T + 2*u + r*(r+min u r+6) ∨
      2*D + 2*a*(u+r) + 2 ≤ 2*T + u^2 + 5*u + r*(r+min u r+6)) :
    2*D + a*(u+r) ≤ 2*T + 2*(u+r) + s := by
  have hs0 : 0 ≤ s := Nat.zero_le _
  have hx := Nat.mul_le_mul_right (u+r) ha
  by_cases h : u ≤ r
  · rw [min_eq_left h] at hcol
    zify at hu h hcol hx hs0 ⊢
    linarith only [hcol, hx, hs0, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  rw [min_eq_right (show r ≤ u by omega)] at hcol hpair
  by_cases h1 : u = r+1
  · rw [h1] at hcol hx ⊢
    linarith only [hcol,hx,hs0]
  have hr := Nat.mul_le_mul_right r (show 2*r+4 ≤ a by omega)
  rcases hpair with hp | hc
  · linarith only [hp,hr,hs0]
  rcases hs with hs | hs
  · have hh := Nat.mul_le_mul_right u (show u+3 ≤ a by omega)
    linarith only [hc,hh,hr,hs0]
  have hh := Nat.mul_le_mul_right u (show u+2 ≤ a by omega)
  linarith only [hc,hh,hr,show u ≤ s+2 by omega]

/-- For at most a-2 new targets, we obtain the half-density estimate
up to a loss of b-2 units in the endpoint case b = a-2. -/
theorem large_group {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A D B : Finset (Fin n))
    (ha : 3 ≤ A.card) (hb : B.Nonempty) (hsize : B.card + 2 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ B, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    {s : ℕ} (hs : B.card + 3 ≤ A.card ∨ B.card ≤ s+2)
    (hhit : ∀ x ∈ B, (A.filter (fun i ↦ dist (p i) (p x) ∈
      D.image (fun y ↦ dist (p i) (p y)))).card ≤ 2) :
    let d := fun i j ↦ dist (p i) (p j)
    2 * (∑ i ∈ A, (D.image (d i)).card) + A.card*B.card ≤
      2 * (∑ i ∈ A, ((D ∪ B).image (d i)).card) + 2*B.card + s := by
  intro d
  have hq := bisector_bound p hp hc
  obtain ⟨U, hU, v, t, ht, hgrid, hout, hmax⟩ := largest_grid A B d hb
  by_cases hu : 2 ≤ U.card
  swap
  · have hcount := outside_count p hp hc A B ha hr (u := 2) (by decide)
      (fun S hS x z hz h ↦ (hmax S hS x z hz h).trans (by omega))
    have hmix := (reuse A D B d hhit).2
    linarith only [hcount, hmix, Nat.mul_le_mul_right B.card hsize, Nat.zero_le s]
  let R := B \ U
  have hR : R ⊆ B := sdiff_subset
  have hcard : B.card = U.card + R.card := by
    rw [← card_union_of_disjoint (show Disjoint U R from sdiff_disjoint.symm),
      union_sdiff_of_subset hU]
  have hres : 2 * A.card * R.card + 2 * R.card ≤
      R.card * (R.card + min U.card R.card) + 2 * (∑ i ∈ A, (R.image (d i)).card) := by
    by_cases hn : R.Nonempty
    · have hpos := card_pos.mpr hn
      exact outside_count p hp hc A R ha hr (by omega) (fun S hS x z hz h ↦
        le_min (hmax S (hS.trans hR) x z hz h) (card_le_card hS))
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  have hmix := (reuse A (D ∪ U) R d (k := 4) (by
    intro x hx
    have hg := grid_hits p hc A U hr ht hgrid (hout x hx)
    simp only [image_union, mem_union, filter_or]
    exact (card_union_le _ _).trans (Nat.add_le_add (hhit x (hR hx)) hg))).2
  rw [union_assoc, union_sdiff_of_subset hU] at hmix
  obtain ⟨hh, hover⟩ := reuse A D U d (k := 2) (fun x hx ↦ hhit x (hU hx))
  have hcol := basic_count d hq A U
  rw [hcard] at hsize hs ⊢
  apply group_arithmetic hu hsize hs
  · linarith only [hres, hmix, hover, hcol]
  by_cases hsmall : ∀ i ∈ A, ∀ r : ℝ, (U.filter (fun x ↦ d i x = r)).card ≤ 2
  · left
    have hpairs := sum_le_sum (s := A) fun i hi ↦ pair_pin D U (d i) (hsmall i hi)
    simp only [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hpairs
    linarith only [hres, hmix, hh, hpairs]
  right
  push Not at hsmall
  obtain ⟨c, hcA, r, hbig⟩ := hsmall
  have hoU : ∀ i ∈ U, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j := fun i hi ↦ ho i (hU hi)
  obtain ⟨hon, _⟩ := profile_circle p hc A U ha hr hoU ht hgrid hcA hbig
  have hm := centered_count A U d hq hcA hon (card_pos.mp (by omega))
  linarith only [hres, hmix, hover, hm]

/-- Equality in the rational sum estimate forces the parity classes
to have equal size, and each size must be even. -/
theorem parity_arithmetic {s a b U T : ℕ} (hc : s = a+b)
    (hb : 0 < b) (hba : b ≤ a)
    (hU : a^2 + 2*a ≤ 2*U) (hT : 2*T ≤ s^2 + 2*s)
    (hbudget : s^2 * (U + a*b + b) + 2*a*b^2*(s+1) ≤
      s^2 * (T+0) + b^2 * (a*b + 2*U)) :
    s % 4 = 0 := by
  subst s
  zify at hb hba hU hT hbudget
  have hc : 0 < ((a : ℤ) + b)^2 - 2*b^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (a : ℤ) - b by omega) (show 0 ≤ (a : ℤ) + b by omega)]
  have hs : 0 < ((a : ℤ) + b)^2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hU hc.le
  have h₂ := mul_le_mul_of_nonneg_left hT hs.le
  have he : a = b := by
    by_contra hn
    have hab : 0 < (a : ℤ)-b := by omega
    have hz : 0 < (b : ℤ)^2 * (a+b) * (a-b) := by positivity
    linarith only [hbudget, h₁, h₂, hz]
  subst b
  have hu : (a : ℤ)^2 + 2*a = 2*U := by
    by_contra hn
    have hh := mul_lt_mul_of_pos_left (hU.lt_of_ne hn) hc
    linarith only [hbudget, hh, h₂]
  have hev : a % 2 = 0 := by
    have hz := pair_parity (a : ℤ) 0
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero] at hz
    omega
  omega

theorem rational_equality {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A : Finset (Fin n)) (ha : 3 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hT : 2 * (∑ i ∈ A, (A.image (fun j ↦ dist (p i) (p j))).card) ≤
      A.card^2 + 2*A.card) : A.card % 4 = 0 := by
  let d := fun i j ↦ dist (p i) (p j)
  obtain ⟨X,Y,hpos,htie⟩ := integral_model p hp A hr
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < A.card by omega)
  obtain ⟨P,Q,hd,hu,hq,hqp,hsep⟩ := parity_split A d hi hj X Y
    (hpos i hi j hj hij) htie
  have he : A.card = P.card+Q.card := by rw [← hu,card_union_of_disjoint hd]
  have hsub : P ⊆ A := by rw [← hu]; exact subset_union_left
  have hU := rational_sum_on p hp hc P (by omega) fun x hx ↦ hr _ (hsub hx)
  have hz : (∑ i ∈ A, (P.image (d i) ∩ Q.image (d i)).card) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [disjoint_iff_inter_eq_empty.mp (hsep x hx), card_empty]
  apply parity_arithmetic he hq hqp hU hT
  rw [← hz]
  exact cut_budget d (bisector_bound p hp hc) hd hu

/-- At equality, deleting a target costs no radius. Each target must
therefore be accounted for at every pin, and all quotas are attained. -/
theorem witness_budget {ι : Type} [Fintype ι] [DecidableEq ι]
    (A D X : Finset ι) (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (h : ∀ x ∈ X, (A.filter (fun i ↦ d i x ∈ D.image (d i))).card ≤ 2)
    (ha : A.card = 2*X.card)
    (he : (∑ i ∈ A, ((D ∪ X).image (d i)).card) + X.card^2 + X.card ≤
      (∑ i ∈ A, (D.image (d i)).card) + A.card*X.card)
    {x : ι} (hx : x ∈ X) :
    (A.filter (fun i ↦ d i x ∈ D.image (d i))).card = 2 ∧
    (∀ y ∈ X, x ≠ y → (A.filter (fun i ↦ d i x = d i y)).card = 2) ∧
    ∀ i ∈ A, (if d i x ∈ D.image (d i) then 1 else 0) +
      ((X.erase x).filter (fun y ↦ d i x = d i y)).card = 1 := by
  let R := X.erase x
  have hr : R.card + 1 = X.card := card_erase_add_one hx
  have he' := small_group A D R d hq (fun y hy ↦ h y (mem_erase.mp hy).2)
  have heq : (∑ i ∈ A, ((D ∪ X).image (d i)).card) ≤
      ∑ i ∈ A, ((D ∪ R).image (d i)).card := by
    rw [ha, ← hr] at he he'
    linarith only [he, he']
  have hin (i : ι) (_ : i ∈ A) :
      (D ∪ R).image (d i) ⊆ (D ∪ X).image (d i) :=
    image_mono _ (union_subset_union (Subset.refl _) (erase_subset _ _))
  have hrow := fun i hi ↦ card_le_card (hin i hi)
  have hall := (sum_eq_sum_iff_of_le hrow).mp ((sum_le_sum hrow).antisymm heq)
  let W := fun i ↦ (if d i x ∈ D.image (d i) then 1 else 0) +
    (R.filter (fun y ↦ d i x = d i y)).card
  have hw (i : ι) (hi : i ∈ A) : 1 ≤ W i := by
    have hu := eq_of_subset_of_card_le (hin i hi) (hall i hi).ge
    have hm : d i x ∈ (D ∪ R).image (d i) := by
      rw [hu]
      exact mem_image_of_mem _ (mem_union_right D hx)
    rw [image_union] at hm
    unfold W
    split
    · omega
    next hn =>
      obtain ⟨y,hy,hyx⟩ := mem_image.mp ((mem_union.mp hm).resolve_left hn)
      exact Nat.le_add_left_of_le (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,hyx.symm⟩⟩)
  let F := fun y ↦ (A.filter (fun i ↦ d i x = d i y)).card
  have hf (y : ι) (hy : y ∈ R) : F y ≤ 2 := by
    exact (card_le_card (filter_subset_filter _ (subset_univ A))).trans
      (hq x y (mem_erase.mp hy).1.symm)
  have hsum : (∑ i ∈ A, W i) = (A.filter (fun i ↦ d i x ∈ D.image (d i))).card +
      ∑ y ∈ R, F y := by
    simp only [W,F,sum_add_distrib,card_filter]
    rw [sum_comm (s := A) (t := R)]
  have hw' := sum_le_sum hw
  have hf' := sum_le_sum hf
  have hx' := h x hx
  simp only [sum_const, smul_eq_mul, mul_one] at hw' hf'
  refine ⟨by omega, ?_, ?_⟩
  · intro y hy hyx
    apply (sum_eq_sum_iff_of_le hf).mp _ y (mem_erase.mpr ⟨hyx.symm,hy⟩)
    rw [sum_const, smul_eq_mul]
    omega
  · intro i hi
    refine ((sum_eq_sum_iff_of_le hw).mp ?_ i hi).symm
    rw [sum_const, smul_eq_mul, mul_one]
    omega

/-- In a group attaining the two-witness bound on every pair, two
different old radii at one pin would make a translated triple rational.
This would also make the pin rational in that translation. -/
theorem one_old_radius {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A X : Finset (Fin n)) (hx3 : 3 ≤ X.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ x ∈ X, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p x j)
    (htwo : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (A.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))).card = 2)
    {i : Fin n} (hi : i ∈ A)
    {x y : Fin n} (hx : x ∈ X) (hy : y ∈ X)
    (hxo : dist (p i) (p x) ∈ A.image (fun j ↦ dist (p i) (p j)))
    (hyo : dist (p i) (p y) ∈ A.image (fun j ↦ dist (p i) (p j))) :
    dist (p i) (p x) = dist (p i) (p y) := by
  by_contra hn
  have hxy : x ≠ y := by rintro rfl; exact hn rfl
  have hdir (a : Fin n) (ha : a ∈ X) (b : Fin n) (hb : b ∈ X) (hab : a ≠ b) :
      ∃ t : ℝ, t ≠ 0 ∧ ∀ j, ∃ q : ℚ, p a j - p b j = t*q := by
    obtain ⟨j,hj,k,hk,hjk⟩ := one_lt_card.mp (show 1 <
      (A.filter (fun l ↦ dist (p l) (p a) = dist (p l) (p b))).card by
      rw [htwo a ha b hb hab]; decide)
    rw [mem_filter] at hj hk
    exact rational_direction (hr j hj.1) (hr k hk.1) (hp.ne hjk) (hp.ne hab) hj.2 hk.2
  have hprof (a : Fin n) (ha : a ∈ X) (b : Fin n) (hb : b ∈ X) (hab : a ≠ b)
      {t : ℝ} (ht : ∀ j, ∃ q : ℚ, p a j - p b j = t*q) :
      ∃ q : ℚ, dist (p i) (p a)^2 - dist (p i) (p b)^2 = t*q := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 <
      (A.filter (fun l ↦ dist (p l) (p a) = dist (p l) (p b))).card by
      rw [htwo a ha b hb hab]; decide)
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    exact profile_at (hr j hj) (hr i hi) ht ⟨0,by simp [he]⟩
  have hold (r : ℝ) (hr' : r ∈ A.image (fun j ↦ dist (p i) (p j))) :
      ∃ q : ℚ, (q : ℝ) = r^2 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hr'
    choose I hI using hr i hi
    choose J hJ using hr j hj
    refine ⟨(I 0-J 0)^2 + (I 1-J 1)^2,?_⟩
    push_cast
    rw [hI,hI,hJ,hJ,dist_sq_coord]
  obtain ⟨a,ha⟩ := hold _ hxo
  obtain ⟨b,hb⟩ := hold _ hyo
  obtain ⟨t,_,ht⟩ := hdir x hx y hy hxy
  have hxyr : ∀ j, ∃ q : ℚ, p x j - p y j = 1*q := by
    have hne : dist (p i) (p x)^2 - dist (p i) (p y)^2 ≠ 0 := by
      intro he
      apply hn
      nlinarith [dist_nonneg (x := p i) (y := p x), dist_nonneg (x := p i) (y := p y)]
    intro j
    exact scale_transfer hne ⟨a-b,by push_cast; rw [ha,hb,one_mul]⟩
      (hprof x hx y hy hxy ht) (ht j)
  obtain ⟨z,hz,hzy⟩ := exists_mem_ne (s := X.erase x) (by rw [card_erase_of_mem hx]; omega) y
  obtain ⟨hzx,hz⟩ := mem_erase.mp hz
  have hzx' := grid_intersection one_ne_zero hxyr (hdir x hx z hz hzx.symm)
    (hdir y hy z hz hzy.symm) (nonzero_area hc hzx.symm hxy hzy)
  obtain ⟨c,hc'⟩ := hprof z hz x hx hzx hzx'
  have hrat := rational_location (x := p y - p x) (y := 0) (z := p z - p x)
    (t := p i - p x)
    (by simpa using nonzero_area hc hxy.symm hzy.symm hzx.symm)
    (by intro j; obtain ⟨q,hq⟩ := grid_reverse hxyr j; exact ⟨q,by simpa using hq.symm⟩)
    (by intro j; exact ⟨0,by simp⟩)
    (by intro j; obtain ⟨q,hq⟩ := hzx' j; exact ⟨q,by simpa using hq.symm⟩)
    ⟨b,by rw [dist_sub_right,dist_comm,hb]⟩
    ⟨a,by rw [dist_zero_left,← dist_eq_norm,ha]⟩
    ⟨c+a,by
      push_cast
      rw [dist_sub_right,dist_comm,ha]
      linarith only [hc']⟩
  apply ho x hx
  intro j
  obtain ⟨r, hr'⟩ := hr i hi j
  obtain ⟨s, hs⟩ := hrat j
  refine ⟨r-s,?_⟩
  push_cast
  rw [hr',hs]
  simp

/-- If every new radius occurs twice and precisely one target uses
an old radius, the number of targets in the group is odd. -/
theorem one_old_odd {ι : Type} [DecidableEq ι] (X : Finset ι) (D : Finset ℝ) (f : ι → ℝ)
    {x : ι} (hx : x ∈ X) (hxo : f x ∈ D)
    (hold : ∀ y ∈ X, f y ∈ D → f x = f y)
    (hw : ∀ y ∈ X, (if f y ∈ D then 1 else 0) +
      ((X.erase y).filter (fun z ↦ f y = f z)).card = 1) :
    X.card % 2 = 1 := by
  let R := X.erase x
  have hn (y : ι) (hy : y ∈ R) : f x ≠ f y := by
    intro he
    have hh := hw x hx
    rw [if_pos hxo] at hh
    have hb : 0 < ((X.erase x).filter (fun z ↦ f x = f z)).card :=
      card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,he⟩⟩
    omega
  have hf (r : ℝ) (hr : r ∈ R.image f) : (R.filter (fun y ↦ f y = r)).card = 2 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    have hyX := (mem_erase.mp hy).2
    have hny := hn y hy
    have hno : f y ∉ D := fun h ↦ hny (hold y hyX h)
    have hh := hw y hyX
    rw [if_neg hno, zero_add, filter_erase, card_erase_of_mem
      (show y ∈ X.filter (fun z ↦ f y = f z) from mem_filter.mpr ⟨hyX,rfl⟩)] at hh
    have he : R.filter (fun z ↦ f z = f y) = X.filter (fun z ↦ f y = f z) := by
      unfold R
      rw [filter_erase, erase_eq_of_notMem (by simp [hny])]
      exact filter_congr (fun z _ ↦ eq_comm)
    rw [he]
    omega
  have hcard := card_eq_sum_card_fiberwise
    (show Set.MapsTo f (↑R : Set ι) ↑(R.image f) from fun _ hy ↦ mem_image_of_mem f hy)
  rw [sum_congr rfl hf, sum_const, smul_eq_mul] at hcard
  have he : R.card + 1 = X.card := card_erase_add_one hx
  omega

/-- In a balanced split, equality would require each half of the
exterior to be even, while the first would have one old radius and
pairs of new radii at a suitable rational pin. -/
theorem balanced_groups {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A X Y : Finset (Fin n))
    (ha : A.card = X.card + Y.card) (hsize : 7 ≤ A.card)
    (heq : X.card = Y.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ X, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hX : ∀ x ∈ X, (A.filter (fun i ↦ dist (p i) (p x) ∈
      A.image (fun z ↦ dist (p i) (p z)))).card ≤ 2)
    (hY : ∀ y ∈ Y, (A.filter (fun i ↦ dist (p i) (p y) ∈
      (A ∪ X).image (fun z ↦ dist (p i) (p z)))).card ≤ 2) :
    A.card^2 < ∑ i ∈ A, ((A ∪ X ∪ Y).image (fun j ↦ dist (p i) (p j))).card := by
  by_contra! h
  let d := fun i j ↦ dist (p i) (p j)
  have hq := bisector_bound p hp hc
  have hs : A.card = 2*X.card := by omega
  have hbase := rational_sum_on p hp hc A (by omega) hr
  have hxs := small_group A A X d hq hX
  have hys := small_group A (A ∪ X) Y d hq hY
  dsimp only [d] at hxs hys
  rw [← heq,hs] at hys
  rw [hs] at hbase hxs h
  have hpar := rational_equality p hp hc A (by omega) hr (by
    rw [hs]
    linarith only [h,hxs,hys])
  have hw (x : Fin n) (hx : x ∈ X) := witness_budget A A X d hq hX hs (by
    rw [hs]
    dsimp only [d]
    linarith only [h,hbase,hys]) hx
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (A.filter (fun i ↦ d i x ∈ A.image (d i))).card by
    rw [(hw x hx).1]; decide)
  obtain ⟨hi,hxo⟩ := mem_filter.mp hi
  have hh := one_old_odd X (A.image (d i)) (d i) hx hxo
    (fun y hy hyo ↦ one_old_radius p hp hc A X (by omega) hr ho
      (fun z hz ↦ (hw z hz).2.1) hi hx hy hxo hyo)
    (fun y hy ↦ (hw y hy).2.2 i hi)
  omega

/-- A saving of x(y-x) in the smaller group more than compensates
for the loss of at most y-2 in the larger one. -/
theorem split_arithmetic {a x y D E T : ℕ} (ha : a = x+y)
    (hx : 2 ≤ x) (hy : 2 ≤ y) (hne : x ≠ y)
    (hbase : a^2 + 2*a ≤ 2*D)
    (hxs : D + a*x ≤ E + x^2 + x) (hys : E + a*y ≤ T + y^2 + y)
    (hxl : 2*D + a*x + 2 ≤ 2*E + 3*x) (hyl : 2*E + a*y + 2 ≤ 2*T + 3*y) :
    a^2 < T := by
  subst a
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : x+1 ≤ y := h
    have hhx : 1 ≤ x := by omega
    zify at hh hhx hbase hxs hyl ⊢
    linarith only [hbase,hxs,hyl,mul_nonneg (sub_nonneg.mpr hhx) (sub_nonneg.mpr hh)]
  have hh : y+1 ≤ x := h
  have hhy : 1 ≤ y := by omega
  zify at hh hhy hbase hys hxl ⊢
  linarith only [hbase,hys,hxl,mul_nonneg (sub_nonneg.mpr hhy) (sub_nonneg.mpr hh)]

/-- A partition of the exterior vertices into two groups,
both of size at least two, suffices if each vertex in the second
group can match an earlier radius at no more than two rational pins. -/
theorem split_exterior {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A X Y : Finset (Fin n))
    (ha : A.card = X.card + Y.card) (hx : 2 ≤ X.card) (hy : 2 ≤ Y.card)
    (hsize : 7 ≤ A.card) (hcover : A ∪ X ∪ Y = univ)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ X ∪ Y, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hsep : ∀ y ∈ Y, (A.filter (fun i ↦ dist (p i) (p y) ∈
      (A ∪ X).image (fun x ↦ dist (p i) (p x)))).card ≤ 2) :
    ∃ i ∈ A, A.card < (univ.image (fun j ↦ dist (p i) (p j))).card := by
  let d := fun i j ↦ dist (p i) (p j)
  have hq := bisector_bound p hp hc
  have hoX := fun x hx ↦ ho x (mem_union_left Y hx)
  have hoY := fun y hy ↦ ho y (mem_union_right X hy)
  have hitX (x : Fin n) (hx : x ∈ X) :
      (A.filter (fun i ↦ d i x ∈ A.image (d i))).card ≤ 2 := by
    refine (card_le_card ?_).trans (outsider_quota hc A hr (hoX x hx))
    intro i hi
    obtain ⟨hi, hix⟩ := mem_filter.mp hi
    obtain ⟨y, hy, he⟩ := mem_image.mp hix
    choose u hu using hr i hi
    choose v hv using hr y hy
    refine mem_filter.mpr ⟨hi, (u 0-v 0)^2 + (u 1-v 1)^2, ?_⟩
    change (↑((u 0-v 0)^2 + (u 1-v 1)^2 : ℚ) : ℝ) = (d i x)^2
    rw [← he]
    push_cast
    rw [hu, hu, hv, hv, dist_sq_coord]
  have hbase := rational_sum_on p hp hc A (by omega) hr
  have hxs := small_group A A X d hq hitX
  have hys := small_group A (A ∪ X) Y d hq hsep
  have hxl := large_group p hp hc A A X (by omega) (card_pos.mp (by omega)) (by omega)
    hr hoX (s := X.card-2) (.inr (by omega)) hitX
  have hyl := large_group p hp hc A (A ∪ X) Y (by omega) (card_pos.mp (by omega)) (by omega)
    hr hoY (s := Y.card-2) (.inr (by omega)) hsep
  dsimp only [d] at hxs hys hxl hyl
  have ht : A.card^2 < ∑ i ∈ A, ((A ∪ X ∪ Y).image (fun j ↦ dist (p i) (p j))).card := by
    by_cases h : X.card = Y.card
    · exact balanced_groups p hp hc A X Y ha hsize h hr hoX hitX hsep
    exact split_arithmetic ha hx hy h hbase hxs hys (by omega) (by omega)
  rw [hcover] at ht
  by_contra! h
  have hh := sum_le_sum h
  rw [sum_const, smul_eq_mul, ← pow_two] at hh
  exact ht.not_ge hh

theorem scalar_mem {V : Submodule ℚ ℝ} (q : ℚ) {x : ℝ} (h : x ∈ V) :
    (q : ℝ)*x ∈ V := by
  simpa only [Rat.smul_def] using V.smul_mem q h

theorem rational_mem {V : Submodule ℚ ℝ} (hV : 1 ∈ V) (q : ℚ) : (q : ℝ) ∈ V := by
  simpa using scalar_mem q hV

theorem rational_lifted {V : Submodule ℚ ℝ} (hV : 1 ∈ V) {x : ℝ²}
    (hx : ∀ j, ∃ q : ℚ, (q : ℝ) = x j) : (x 0 ∈ V ∧ x 1 ∈ V ∧ x 0 ^ 2 + x 1 ^ 2 ∈ V) := by
  choose X hX using hx
  rw [← hX, ← hX]
  exact ⟨rational_mem hV _, rational_mem hV _, by
    have hh := rational_mem hV ((X 0)^2 + (X 1)^2)
    push_cast at hh
    exact hh⟩

theorem radius_mem {V : Submodule ℚ ℝ} (hV : 1 ∈ V) {a x : ℝ²}
    (ha : ∀ j, ∃ q : ℚ, (q : ℝ) = a j) (hx : (x 0 ∈ V ∧ x 1 ∈ V ∧ x 0 ^ 2 + x 1 ^ 2 ∈ V)) :
    dist a x ^ 2 ∈ V := by
  choose A hA using id ha
  have hh := V.sub_mem (V.add_mem (rational_lifted hV ha).2.2 hx.2.2)
    (V.add_mem (scalar_mem (2*A 0) hx.1) (scalar_mem (2*A 1) hx.2.1))
  push_cast at hh
  rw [hA, hA] at hh
  rw [dist_sq_coord, show (a 0 - x 0)^2 + (a 1 - x 1)^2 =
    (a 0^2 + a 1^2) + (x 0^2 + x 1^2) - (2*a 0*x 0 + 2*a 1*x 1) by ring]
  exact hh

theorem linear_solve {V : Submodule ℚ ℝ} {a b c d : ℚ} {u v : ℝ}
    (hdet : (a : ℝ)*d - b*c ≠ 0)
    (h1 : 2*a*u + 2*b*v ∈ V) (h2 : 2*c*u + 2*d*v ∈ V) :
    u ∈ V ∧ v ∈ V := by
  have hne : (2 : ℝ)*((a : ℝ)*d - b*c) ≠ 0 := mul_ne_zero two_ne_zero hdet
  have hu := scalar_mem (1/(2*(a*d-b*c))) (V.sub_mem (scalar_mem d h1) (scalar_mem b h2))
  have hv := scalar_mem (1/(2*(a*d-b*c))) (V.sub_mem (scalar_mem a h2) (scalar_mem c h1))
  push_cast at hu hv
  constructor
  · convert hu using 1
    rw [one_div, inv_mul_eq_div, eq_div_iff hne]
    ring
  · convert hv using 1
    rw [one_div, inv_mul_eq_div, eq_div_iff hne]
    ring

/-- Three matches to a linear space of profiles force membership,
because the three pins have nonzero area. -/
theorem lifted_of_three {V : Submodule ℚ ℝ} (hV : 1 ∈ V) {a b c x : ℝ²}
    (hdet : (a 0 - b 0)*(c 1 - b 1) - (a 1 - b 1)*(c 0 - b 0) ≠ 0)
    (ha : ∀ j, ∃ q : ℚ, (q : ℝ) = a j)
    (hb : ∀ j, ∃ q : ℚ, (q : ℝ) = b j)
    (hc : ∀ j, ∃ q : ℚ, (q : ℝ) = c j)
    (da : dist a x ^ 2 ∈ V) (db : dist b x ^ 2 ∈ V) (dc : dist c x ^ 2 ∈ V) :
    (x 0 ∈ V ∧ x 1 ∈ V ∧ x 0 ^ 2 + x 1 ^ 2 ∈ V) := by
  choose A hA using id ha
  choose B hB using id hb
  choose C hC using id hc
  have va := V.sub_mem (rational_lifted hV ha).2.2 da
  have vb := V.sub_mem (rational_lifted hV hb).2.2 db
  have vc := V.sub_mem (rational_lifted hV hc).2.2 dc
  rw [dist_sq_coord] at va vb vc
  have h := linear_solve (V := V) (u := x 0) (v := x 1)
    (a := A 0 - B 0) (b := A 1 - B 1) (c := C 0 - B 0) (d := C 1 - B 1)
    (by push_cast; simpa only [hA, hB, hC] using hdet)
    (by push_cast; rw [hA,hA,hB,hB]; convert V.sub_mem va vb using 1; ring)
    (by push_cast; rw [hC,hC,hB,hB]; convert V.sub_mem vc vb using 1; ring)
  refine ⟨h.1,h.2,?_⟩
  have hh := V.sub_mem (V.add_mem (scalar_mem (2*A 0) h.1) (scalar_mem (2*A 1) h.2)) va
  push_cast at hh
  rw [hA, hA] at hh
  convert hh using 1
  ring

/-- The subspace need only be closed under rational scalar multiplication.
In particular, it can also be the underlying rational vector space of
a subfield. -/
theorem linear_split {m : ℕ} (hm : 7 ≤ m) (p : Fin (2*m) → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p)
    (hrat : (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card = m)
    (V : Submodule ℚ ℝ) (hV : 1 ∈ V)
    (hsize : let k := (univ.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))).card
      m+2 ≤ k ∧ k+2 ≤ 2*m) :
    ∃ i, (∀ j, ∃ r : ℚ, (r : ℝ) = p i j) ∧
      m < (univ.image (fun j ↦ dist (p i) (p j))).card := by
  let A := univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
  let C := univ.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))
  let X := C \ A
  let Y := univ \ C
  have hr (i : Fin (2*m)) (hi : i ∈ A) := (mem_filter.mp hi).2
  have hsub : A ⊆ C := fun i hi ↦
    mem_filter.mpr ⟨mem_univ i, rational_lifted hV (hr i hi)⟩
  have hAX : A ∪ X = C := union_sdiff_of_subset hsub
  have hcover : A ∪ X ∪ Y = univ := by rw [hAX, union_sdiff_of_subset (subset_univ C)]
  change A.card = m at hrat
  change m+2 ≤ C.card ∧ C.card+2 ≤ 2*m at hsize
  have hX : X.card = C.card - A.card := card_sdiff_of_subset hsub
  have hY : Y.card = 2*m - C.card := by
    rw [show Y = univ \ C from rfl, card_sdiff_of_subset (subset_univ C), card_univ,
      Fintype.card_fin]
  have ho : ∀ i ∈ X ∪ Y, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j := by
    intro i hi hir
    have hiA : i ∈ A := mem_filter.mpr ⟨mem_univ i, hir⟩
    rcases mem_union.mp hi with h | h
    · exact (mem_sdiff.mp h).2 hiA
    · exact (mem_sdiff.mp h).2 (hsub hiA)
  have hsep (y : Fin (2*m)) (hy : y ∈ Y) :
      (A.filter (fun i ↦ dist (p i) (p y) ∈ (A ∪ X).image
        (fun x ↦ dist (p i) (p x)))).card ≤ 2 := by
    rw [hAX]
    let T := A.filter (fun i ↦ dist (p i) (p y) ∈ C.image (fun x ↦ dist (p i) (p x)))
    have hh (i : Fin (2*m)) (hi : i ∈ T) : dist (p i) (p y)^2 ∈ V := by
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      obtain ⟨x, hx, hxy⟩ := mem_image.mp he
      rw [← hxy]
      exact radius_mem hV (hr i hi) (mem_filter.mp hx).2
    apply at_most_two T
    intro i j k hi hj hk hij hjk
    have hdet := nonzero_area hc hij.ne (hij.trans hjk).ne hjk.ne
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨mem_univ y,
      lifted_of_three hV hdet (hr i (mem_filter.mp hi).1) (hr j (mem_filter.mp hj).1)
        (hr k (mem_filter.mp hk).1) (hh i hi) (hh j hj) (hh k hk)⟩)
  obtain ⟨i,hi,hh⟩ := split_exterior p hp hc A X Y (by omega) (by omega) (by omega)
    (by omega) hcover hr ho hsep
  exact ⟨i,hr i hi,by rwa [hrat] at hh⟩

theorem separated : ∀ m : ℕ, 7 ≤ m → ∀ p : Fin (2*m) → ℝ²,
  Function.Injective p → IsCcwConvexPolygon p →
  let A := univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
  let B := univ \ A
  A.card = m →
  ∀ X ⊆ B, 2 ≤ X.card → X.card + 2 ≤ m →
    (∀ y ∈ B \ X, (A.filter (fun i ↦ dist (p i) (p y) ∈
      (A ∪ X).image (fun x ↦ dist (p i) (p x)))).card ≤ 2) →
    ∃ i ∈ A, m < (univ.image (fun j ↦ dist (p i) (p j))).card := by
  intro m hm p hp hc A B ha X hXB hx hx' hsep
  let Y := B \ X
  have hb : B.card = m := by
    unfold B
    rw [card_sdiff_of_subset (subset_univ A), card_univ, Fintype.card_fin, ha]
    omega
  have hy : Y.card = m-X.card := by
    have h := card_sdiff_of_subset hXB
    rwa [hb] at h
  have hxy : X ∪ Y = B := union_sdiff_of_subset hXB
  have hcov : A ∪ X ∪ Y = univ := by rw [union_assoc,hxy]; exact union_sdiff_of_subset (subset_univ A)
  have ho : ∀ i ∈ X ∪ Y, ¬∀ j, ∃ r : ℚ, (r : ℝ) = p i j := by
    rw [hxy]
    exact fun i hi h ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i,h⟩)
  obtain ⟨i,hi,hh⟩ := split_exterior p hp hc A X Y (by omega) hx (by omega) (by omega)
    hcov (fun _ h ↦ (mem_filter.mp h).2) ho hsep
  rw [ha] at hh
  exact ⟨i,hi,hh⟩

/-- Across m rational pins, m exterior targets supply at least
m(m-1)/2 radii before overlaps with the rational set are removed. -/
theorem exterior_count {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A B : Finset (Fin n)) (ha : 3 ≤ A.card)
    (hab : A.card = B.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ B, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j) :
    let d := fun i j ↦ dist (p i) (p j)
    A.card^2 ≤ 2 * (∑ i ∈ A, (B.image (d i)).card) + A.card := by
  intro d
  have hq := bisector_bound p hp hc
  obtain ⟨U, hU, v, t, ht, hgrid, hout, hmax⟩ :=
    largest_grid A B d (card_pos.mp (by omega))
  by_cases hu : 2 ≤ U.card
  swap
  · have hcount := outside_count p hp hc A B ha hr (u := 2) (by decide)
      (fun S hS x z hz h ↦ (hmax S hS x z hz h).trans (by omega))
    rw [← hab] at hcount
    linarith only [hcount,ha]
  let R := B \ U
  have hR : R ⊆ B := sdiff_subset
  have hcard : A.card = U.card + R.card := by
    rw [hab, ← card_union_of_disjoint (show Disjoint U R from sdiff_disjoint.symm),
      union_sdiff_of_subset hU]
  have hres : 2 * A.card * R.card + 2 * R.card ≤
      R.card * (R.card + min U.card R.card) + 2 * (∑ i ∈ A, (R.image (d i)).card) := by
    by_cases hn : R.Nonempty
    · have hpos := card_pos.mpr hn
      exact outside_count p hp hc A R ha hr (by omega) (fun S hS x z hz h ↦
        le_min (hmax S (hS.trans hR) x z hz h) (card_le_card hS))
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp
  have hmix := (reuse A U R d (k := 2)
    (fun x hx ↦ grid_hits p hc A U hr ht hgrid (hout x hx))).2
  rw [union_sdiff_of_subset hU] at hmix
  have hcol := basic_count d hq A U
  by_cases h : U.card ≤ R.card
  · rw [min_eq_left h,hcard] at hres
    rw [hcard] at hcol ⊢
    zify at hu h hres hmix hcol ⊢
    linarith only [hu,h,hres,hmix,hcol,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  rw [min_eq_right (by omega)] at hres
  by_cases he : U.card = R.card+1
  · rw [hcard, he] at hres hcol ⊢
    linarith only [hres, hcol, hmix, Nat.zero_le R.card]
  have hu' : A.card*U.card ≤ 2*(∑ i ∈ A, (U.image (d i)).card) + U.card := by
    by_cases hsmall : ∀ i ∈ A, ∀ r : ℝ, (U.filter (fun x ↦ d i x = r)).card ≤ 2
    · have hh := sum_le_sum (s := A) fun i hi ↦ pair_pin ∅ U (d i) (hsmall i hi)
      simp only [image_empty,card_empty,mul_zero,zero_add,empty_union,notMem_empty,
        filter_false,add_zero,sum_const,smul_eq_mul,← mul_sum] at hh
      omega
    push Not at hsmall
    obtain ⟨c,hcA,r,hbig⟩ := hsmall
    obtain ⟨hon,_⟩ := profile_circle p hc A U ha hr (fun i hi ↦ ho i (hU hi)) ht hgrid hcA hbig
    have hm := centered_count A U d hq hcA hon (card_pos.mp (by omega))
    linarith only [hm, Nat.mul_le_mul_right U.card (show U.card ≤ A.card by omega)]
  have hh := Nat.mul_le_mul_right R.card (show 2*R.card+2 ≤ A.card by omega)
  rw [hcard] at hu' hres hh ⊢
  linarith only [hu',hres,hmix,hh,Nat.zero_le R.card]

/-- At least two exterior targets must reuse an old radius. -/
theorem old_pair {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A B : Finset (Fin n)) (ha : 7 ≤ A.card)
    (hab : A.card = B.card) (hu : A ∪ B = univ)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ B, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hbad : ∀ i, (univ.image (fun j ↦ dist (p i) (p j))).card ≤ A.card) :
    let d := fun i j ↦ dist (p i) (p j)
    2 ≤ (B.filter (fun x ↦ ∃ i ∈ A, d i x ∈ A.image (d i))).card := by
  intro d
  let X := B.filter (fun x ↦ ∃ i ∈ A, d i x ∈ A.image (d i))
  have hs := exterior_count p hp hc A B (by omega) hab hr ho
  have hb := rational_sum_on p hp hc A (by omega) hr
  have hh := sum_le_sum (s := A) (fun i _ ↦ hbad i)
  rw [sum_const,smul_eq_mul] at hh
  have hover := overlap_bound hc A X hr (fun i hi ↦ ho i (mem_filter.mp hi).1)
  have he (i : Fin n) (hi : i ∈ A) :
      (A.image (d i) ∩ B.image (d i)).card ≤ (A.image (d i) ∩ X.image (d i)).card := by
    apply card_le_card
    intro r h
    obtain ⟨hA,hB⟩ := mem_inter.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
    exact mem_inter.mpr ⟨hA,mem_image_of_mem _ (mem_filter.mpr ⟨hx,i,hi,hA⟩)⟩
  have himg := image_budget A A B d
  rw [hu] at himg
  change 2 ≤ X.card
  linarith only [ha,hs,hb,hh,hover,sum_le_sum he,himg]

/-- A bisector of two rational vertices admits a rational affine
parametrization by one of the coordinates. -/
theorem onLine_of_tie {x y z : ℝ²}
    (hy : ∀ j, ∃ r : ℚ, (r : ℝ) = y j)
    (hz : ∀ j, ∃ r : ℚ, (r : ℝ) = z j)
    (hne : y ≠ z) (he : dist x y = dist x z) : (∃ j : Fin 2, ∃ a b c d : ℚ, x 0 = a+b*x j ∧ x 1 = c+d*x j ∧
      0 < (b : ℝ)^2 + (d : ℝ)^2) := by
  choose Y hY using hy
  choose Z hZ using hz
  let a := 2*(Y 0-Z 0)
  let b := 2*(Y 1-Z 1)
  let c := (Y 0)^2+(Y 1)^2-((Z 0)^2+(Z 1)^2)
  have heq : (a : ℝ)*x 0 + (b : ℝ)*x 1 = c := by
    have h := congrArg (fun r : ℝ ↦ r^2) he
    rw [dist_sq_coord,dist_sq_coord] at h
    unfold a b c
    push_cast
    rw [hY,hY,hZ,hZ]
    linarith only [h]
  by_cases ha : (a : ℝ) = 0
  · have hb : (b : ℝ) ≠ 0 := by
      intro hb
      unfold a at ha
      unfold b at hb
      push_cast at ha hb
      rw [hY,hZ] at ha hb
      apply hne
      ext j
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith
    refine ⟨0,0,1,c/b,-a/b,by simp,?_,by norm_num; positivity⟩
    push_cast
    field_simp
    linarith only [heq]
  refine ⟨1,c/a,-b/a,0,1,?_,by simp,by norm_num; positivity⟩
  push_cast
  field_simp
  linarith only [heq]

theorem squared_parameter {x : ℝ²} {j : Fin 2} {a b c d : ℚ}
    (hx : x 0 = a+b*x j) (hy : x 1 = c+d*x j)
    {r : ℝ²} (hr : ∀ k, ∃ q : ℚ, (q : ℝ) = r k) :
    ∃ e f : ℚ, dist r x ^ 2 = ((b : ℝ)^2+(d : ℝ)^2)*(x j)^2 + e*x j + f := by
  choose R hR using hr
  refine ⟨2*((a-R 0)*b+(c-R 1)*d),(a-R 0)^2+(c-R 1)^2,?_⟩
  push_cast
  rw [dist_sq_coord,hR,hR]
  conv_lhs => rw [hx,hy]
  ring

theorem complete_square {a b c : ℚ} {t : ℝ} (ha : 0 < (a : ℝ))
    (h : (a : ℝ)*t^2+b*t+c = 0) :
    ∃ q r : ℚ, (t+q)^2 = (r : ℝ) := by
  refine ⟨b/(2*a), (b/(2*a))^2-c/a,?_⟩
  push_cast
  have hn := ha.ne'
  field_simp
  nlinarith only [h,congrArg (fun x : ℝ ↦ x*a) h]

/-- Reusing a rational radius while on a rational bisector confines
both coordinates to one real quadratic extension. -/
theorem old_quadratic {x r : ℝ²} (hx : (∃ j : Fin 2, ∃ a b c d : ℚ, x 0 = a+b*x j ∧ x 1 = c+d*x j ∧
      0 < (b : ℝ)^2 + (d : ℝ)^2))
    (hn : ¬∀ j, ∃ q : ℚ, (q : ℝ) = x j)
    (hr : ∀ j, ∃ q : ℚ, (q : ℝ) = r j)
    (he : ∃ q : ℚ, dist r x ^ 2 = (q : ℝ)) :
    ∃ u : ℝ, (¬∃ q : ℚ, (q : ℝ) = u) ∧ (∃ q : ℚ, u^2 = (q : ℝ)) ∧
      ∀ j, ∃ a b : ℚ, x j = a+b*u := by
  obtain ⟨j,a,b,c,d,hx,hy,hpos⟩ := hx
  obtain ⟨e,f,h⟩ := squared_parameter hx hy hr
  obtain ⟨q,hq⟩ := he
  obtain ⟨w,z,hw⟩ := complete_square (a := b^2+d^2) (b := e) (c := f-q) (t := x j)
    (by push_cast; exact hpos) (by push_cast; linarith only [h,hq])
  have hs : ∀ k, ∃ i l : ℚ, x k = i+l*(x j+w) := by
    intro k
    fin_cases k
    · refine ⟨a-b*w,b,?_⟩
      push_cast
      change x 0 = _
      linear_combination hx
    · refine ⟨c-d*w,d,?_⟩
      push_cast
      change x 1 = _
      linear_combination hy
  refine ⟨x j+w,?_,⟨z,hw⟩,hs⟩
  rintro ⟨l,hl⟩
  apply hn
  intro k
  obtain ⟨s,t,ht⟩ := hs k
  exact ⟨s+t*l,by push_cast; rw [hl,← ht]⟩

/-- Rational span of the two irrational parts and the constant 1. -/
theorem span_three (u v : ℝ) :
    ∃ V : Submodule ℚ ℝ, 1 ∈ V ∧
      ∀ x : ℝ, x ∈ V ↔ ∃ a b c : ℚ, x = a+b*u+c*v := by
  let V : Submodule ℚ ℝ :=
    { carrier := {x | ∃ a b c : ℚ, x = a+b*u+c*v}
      zero_mem' := ⟨0,0,0,by simp⟩
      add_mem' := by
        rintro x y ⟨a,b,c,hx⟩ ⟨d,e,f,hy⟩
        refine ⟨a+d,b+e,c+f,?_⟩
        push_cast
        rw [hx,hy]
        ring
      smul_mem' := by
        rintro q x ⟨a,b,c,hx⟩
        refine ⟨q*a,q*b,q*c,?_⟩
        rw [Rat.smul_def,hx]
        push_cast
        ring }
  exact ⟨V,⟨1,0,0,by simp⟩,fun _ ↦ Iff.rfl⟩

/-- The square of a rational affine expression in a square root is
another such expression. -/
theorem square_in_span {u x : ℝ} (hu : ∃ q : ℚ, u^2 = (q : ℝ))
    (hx : ∃ a b : ℚ, x = a+b*u) :
    ∃ a b : ℚ, x^2 = a+b*u := by
  obtain ⟨q,hq⟩ := hu
  obtain ⟨a,b,rfl⟩ := hx
  refine ⟨a^2+b^2*q,2*a*b,?_⟩
  push_cast
  rw [← hq]
  ring

/-- Remove a mixed product with the conjugate of its coefficient. -/
theorem remove_product {u v : ℝ} {a b c d q : ℚ}
    (hu : ¬∃ r : ℚ, (r : ℝ) = u) (hs : u^2 = (q : ℝ)) (ha : (a : ℝ) ≠ 0)
    (he : ((a : ℝ)*u+b)*v = c+d*u) :
    ∃ r s : ℚ, v = r+s*u := by
  have hn : (a : ℝ)^2*q-b^2 ≠ 0 := by
    intro h
    have hh : ((a : ℝ)*u+b)*(a*u-b) = 0 := by
      linear_combination h + (a : ℝ)^2 * hs
    rcases mul_eq_zero.mp hh with h' | h'
    · exact hu ⟨-b/a,by push_cast; apply (div_eq_iff ha).mpr; linarith⟩
    · exact hu ⟨b/a,by push_cast; apply (div_eq_iff ha).mpr; linarith⟩
  refine ⟨(a*d*q-b*c)/(a^2*q-b^2),(a*c-b*d)/(a^2*q-b^2),?_⟩
  push_cast
  rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hn]
  linear_combination ((a : ℝ)*u-b)*he + ((a : ℝ)*d - a^2*v)*hs

theorem no_mixing {u v t : ℝ}
    (hu : ¬∃ r : ℚ, (r : ℝ) = u)
    (hs : ∃ q : ℚ, u^2 = (q : ℝ)) (hr : ∃ q : ℚ, v^2 = (q : ℝ))
    (ht : ∃ a b c : ℚ, t = a+b*u+c*v) (ht' : ∃ a b c : ℚ, t^2 = a+b*u+c*v) :
    (∃ a b : ℚ, t = a+b*u) ∨ ∃ a b : ℚ, t = a+b*v := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨r,hr⟩ := hr
  obtain ⟨a,b,c,h⟩ := ht
  obtain ⟨d,e,f,h'⟩ := ht'
  by_cases hb : (b : ℝ) = 0
  · exact Or.inr ⟨a,c,by simpa only [hb,zero_mul,add_zero] using h⟩
  by_cases hc : (c : ℝ) = 0
  · exact Or.inl ⟨a,b,by simpa only [hc,zero_mul,add_zero] using h⟩
  obtain ⟨g,k,hk⟩ := remove_product (u := u) (v := v) (a := 2*b*c)
    (b := 2*a*c-f) (c := d-a^2-b^2*q-c^2*r) (d := e-2*a*b) hu hq
    (by push_cast; exact mul_ne_zero (mul_ne_zero two_ne_zero hb) hc) (by
      push_cast
      rw [h] at h'
      linear_combination h' - (b : ℝ)^2*hq - (c : ℝ)^2*hr)
  left
  refine ⟨a+c*g,b+c*k,?_⟩
  push_cast
  rw [h,hk]
  ring

/-- A point on a rational line whose coordinates and squared norm
belong to the span of two square roots uses only one of them. -/
theorem one_radical {u v : ℝ} {x : ℝ²} {V : Submodule ℚ ℝ} (hV : 1 ∈ V)
    (hspan : ∀ t : ℝ, t ∈ V ↔ ∃ a b c : ℚ, t = a+b*u+c*v)
    (hu : ¬∃ r : ℚ, (r : ℝ) = u)
    (hs : ∃ q : ℚ, u^2 = (q : ℝ)) (hr : ∃ q : ℚ, v^2 = (q : ℝ))
    (hx : (∃ j : Fin 2, ∃ a b c d : ℚ, x 0 = a+b*x j ∧ x 1 = c+d*x j ∧
      0 < (b : ℝ)^2 + (d : ℝ)^2))
    (hl : (x 0 ∈ V ∧ x 1 ∈ V ∧ x 0 ^ 2 + x 1 ^ 2 ∈ V)) :
    (∀ k, ∃ a b : ℚ, x k = a+b*u) ∨ ∀ k, ∃ a b : ℚ, x k = a+b*v := by
  obtain ⟨j,a,b,c,d,hx,hy,hpos⟩ := hx
  have hj : x j ∈ V := by fin_cases j; exact hl.1; exact hl.2.1
  obtain ⟨e,f,he⟩ := squared_parameter (r := 0) hx hy (by intro k; exact ⟨0,by simp⟩)
  rw [dist_sq_coord] at he
  simp only [PiLp.zero_apply,zero_sub,neg_sq] at he
  have hsq : x j ^ 2 ∈ V := by
    have hh := scalar_mem (1/(b^2+d^2)) (V.sub_mem (V.sub_mem hl.2.2 (rational_mem hV f))
      (scalar_mem e hj))
    push_cast at hh
    convert hh using 1
    rw [one_div, inv_mul_eq_div, eq_div_iff hpos.ne']
    linarith only [he]
  have hparam (w : ℝ) (hw : ∃ g k : ℚ, x j = g+k*w) : ∀ i, ∃ g k : ℚ, x i = g+k*w := by
    obtain ⟨g,k,hg⟩ := hw
    intro i
    fin_cases i
    · refine ⟨a+b*g,b*k,?_⟩
      push_cast
      change x 0 = _
      rw [hx,hg]
      ring
    · refine ⟨c+d*g,d*k,?_⟩
      push_cast
      change x 1 = _
      rw [hy,hg]
      ring
  exact (no_mixing hu hs hr ((hspan _).mp hj) ((hspan _).mp hsq)).imp (hparam u) (hparam v)

theorem lift_radical {u : ℝ} {x : ℝ²} {V : Submodule ℚ ℝ}
    (hV : 1 ∈ V) (hu : u ∈ V) (hs : ∃ q : ℚ, u^2 = (q : ℝ))
    (hx : ∀ k, ∃ a b : ℚ, x k = a+b*u) :
    (x 0 ∈ V ∧ x 1 ∈ V ∧ x 0 ^ 2 + x 1 ^ 2 ∈ V) := by
  have hmem {z : ℝ} (hz : ∃ a b : ℚ, z = a+b*u) : z ∈ V := by
    obtain ⟨a,b,rfl⟩ := hz
    exact V.add_mem (rational_mem hV a) (scalar_mem b hu)
  exact ⟨hmem (hx 0), hmem (hx 1),
    V.add_mem (hmem (square_in_span hs (hx 0))) (hmem (square_in_span hs (hx 1)))⟩

/-- The subspace alternative stated in the reduction, restricted to
the exterior vertices. -/
theorem exterior_span {m : ℕ} (p : Fin (2*m) → ℝ²) (A B : Finset (Fin (2*m)))
    (ha : A.card = m) (hb : B = univ \ A)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hsize : ∀ V : Submodule ℚ ℝ, 1 ∈ V →
      let k := (univ.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))).card
      k ≤ m+1 ∨ 2*m ≤ k+1)
    (V : Submodule ℚ ℝ) (hV : 1 ∈ V) :
    let k := (B.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))).card
    2 ≤ k → m ≤ k+1 := by
  let C := univ.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))
  have hsub : A ⊆ C := fun i hi ↦
    mem_filter.mpr ⟨mem_univ i, rational_lifted hV (hr i hi)⟩
  have he : B.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V)) = C \ A := by
    ext i
    simp only [C,hb,mem_filter,mem_sdiff,mem_univ,true_and]
    exact and_comm
  have hh : C.card ≤ m+1 ∨ 2*m ≤ C.card+1 := hsize V hV
  dsimp only
  rw [he,card_sdiff_of_subset hsub,ha]
  omega

/-- In a half-rational counterexample, all but at most one vertex
have coordinates in a common real quadratic field. -/
theorem quadratic_concentration {m : ℕ} (hm : 7 ≤ m) (p : Fin (2*m) → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (A B : Finset (Fin (2*m))) (ha : A.card = m) (hb : B = univ \ A)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (ho : ∀ i ∈ B, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hbad : ∀ i, (univ.image (fun j ↦ dist (p i) (p j))).card ≤ m)
    (hties : ∀ z ∈ B, ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ dist (p z) (p i) = dist (p z) (p j))
    (hsize : ∀ V : Submodule ℚ ℝ, 1 ∈ V →
      let k := (univ.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))).card
      k ≤ m+1 ∨ 2*m ≤ k+1) :
    (∃ u : ℝ, (¬∃ r : ℚ, (r : ℝ) = u) ∧ (∃ q : ℚ, u^2 = (q : ℝ)) ∧
    m ≤ (B.filter (fun z ↦ ∀ k, ∃ a b : ℚ, p z k = a+b*u)).card + 1) := by
  let Q := fun u : ℝ ↦ B.filter (fun z ↦ ∀ k, ∃ a b : ℚ, p z k = a+b*u)
  let L := fun V : Submodule ℚ ℝ ↦ B.filter (fun i ↦ (p i 0 ∈ V ∧ p i 1 ∈ V ∧ p i 0 ^ 2 + p i 1 ^ 2 ∈ V))
  have hs (V : Submodule ℚ ℝ) (hV : 1 ∈ V) :
      2 ≤ (L V).card → m ≤ (L V).card+1 := exterior_span p A B ha hb hr hsize V hV
  have hline (x : Fin (2*m)) (hx : x ∈ B) :
      (∃ j : Fin 2, ∃ a b c d : ℚ, p x 0 = a+b*p x j ∧ p x 1 = c+d*p x j ∧
      0 < (b : ℝ)^2 + (d : ℝ)^2) := by
    obtain ⟨i,hi,j,hj,hij,he⟩ := hties x hx
    exact onLine_of_tie (hr _ hi) (hr _ hj) (hp.ne hij) he
  have hLift {w : ℝ} (hw : ∃ q : ℚ, w^2 = (q : ℝ)) {V : Submodule ℚ ℝ}
      (hV : 1 ∈ V) (hwV : w ∈ V) : Q w ⊆ L V := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, lift_radical hV hwV hw hh⟩
  have hfinal (w : ℝ) (hw : ∃ q : ℚ, w^2 = (q : ℝ)) (h : 2 ≤ (Q w).card) :
      m ≤ (Q w).card+1 := by
    obtain ⟨V,hV,hspan⟩ := span_three w 0
    have hwV : w ∈ V := (hspan _).mpr ⟨0,1,0,by simp⟩
    have hsub : L V ⊆ Q w := by
      intro i hi
      obtain ⟨hi,h0,h1,_⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,?_⟩
      intro j
      have hj : p i j ∈ V := by fin_cases j; exact h0; exact h1
      obtain ⟨a,b,c,he⟩ := (hspan _).mp hj
      exact ⟨a,b,by simpa using he⟩
    have hcard := card_le_card hsub
    have hcount := hs V hV (h.trans (card_le_card (hLift hw hV hwV)))
    omega
  let d := fun i j ↦ dist (p i) (p j)
  let T := B.filter (fun x ↦ ∃ i ∈ A, d i x ∈ A.image (d i))
  have hT : 2 ≤ T.card := by
    have hcard : A.card = B.card := by
      rw [hb,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,ha]
      omega
    exact old_pair p hp hc A B (by omega) hcard
      (by rw [hb]; exact union_sdiff_of_subset (subset_univ A)) hr ho
      (fun i ↦ by rw [ha]; exact hbad i)
  have hroot (x : Fin (2*m)) (hx : x ∈ T) :
      ∃ u : ℝ, (¬∃ r : ℚ, (r : ℝ) = u) ∧ (∃ q : ℚ, u^2 = (q : ℝ)) ∧ x ∈ Q u := by
    obtain ⟨hx,i,hi,he⟩ := mem_filter.mp hx
    obtain ⟨j,hj,hj'⟩ := mem_image.mp he
    have hh : ∃ q : ℚ, dist (p i) (p x)^2 = (q : ℝ) := by
      choose I hI using hr i hi
      choose J hJ using hr j hj
      refine ⟨(I 0-J 0)^2+(I 1-J 1)^2,?_⟩
      push_cast
      change d i x ^2 = _
      rw [← hj',hI,hI,hJ,hJ,dist_sq_coord]
    obtain ⟨u,hn,hq,hx'⟩ := old_quadratic (hline x hx) (ho x hx) (hr i hi) hh
    exact ⟨u,hn,hq,mem_filter.mpr ⟨hx,hx'⟩⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hT
  obtain ⟨u,hu,hu',hxu⟩ := hroot x hx
  obtain ⟨v,hv,hv',hyv⟩ := hroot y hy
  obtain ⟨V,hV,hspan⟩ := span_three u v
  have huV : u ∈ V := (hspan _).mpr ⟨0,1,0,by simp⟩
  have hvV : v ∈ V := (hspan _).mpr ⟨0,0,1,by simp⟩
  have hcount := hs V hV (one_lt_card.mpr
    ⟨x,hLift hu' hV huV hxu,y,hLift hv' hV hvV hyv,hxy⟩)
  have hsub : L V ⊆ Q u ∪ Q v := by
    intro z hz
    obtain ⟨hz,hl⟩ := mem_filter.mp hz
    rcases one_radical hV hspan hu hu' hv' (hline z hz) hl with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz,h⟩)
  have hcard := (card_le_card hsub).trans (card_union_le _ _)
  by_cases h : 2 ≤ (Q u).card
  · exact ⟨u,hu,hu',hfinal u hu' h⟩
  exact ⟨v,hv,hv',hfinal v hv' (by omega)⟩

/-- The arithmetic of the rational span of 1 and a square root.
Cancellation uses the conjugate of the nonzero multiplier. -/
theorem radical_space {u : ℝ} (hu : ¬∃ r : ℚ, (r : ℝ) = u)
    (hs : ∃ q : ℚ, u^2 = (q : ℝ)) :
    ∃ V : Submodule ℚ ℝ, 1 ∈ V ∧
      (∀ x : ℝ, x ∈ V ↔ ∃ a b : ℚ, x = a+b*u) ∧
      (∀ x ∈ V, ∀ y ∈ V, x*y ∈ V) ∧
      (∀ x ∈ V, x ≠ 0 → ∀ y : ℝ, x*y ∈ V → y ∈ V) := by
  obtain ⟨q,hq⟩ := hs
  obtain ⟨V,hV,hspan⟩ := span_three u 0
  have he (x : ℝ) : x ∈ V ↔ ∃ a b : ℚ, x = a+b*u := by
    rw [hspan]
    constructor
    · rintro ⟨a,b,c,h⟩
      exact ⟨a,b,by simpa using h⟩
    · rintro ⟨a,b,h⟩
      exact ⟨a,b,0,by simpa using h⟩
  refine ⟨V,hV,he,?_,?_⟩
  · intro x hx y hy
    obtain ⟨a,b,rfl⟩ := (he x).mp hx
    obtain ⟨c,d,rfl⟩ := (he y).mp hy
    refine (he _).mpr ⟨a*c+b*d*q,a*d+b*c,?_⟩
    push_cast
    rw [← hq]
    ring
  intro x hx hn y hy
  obtain ⟨a,b,hx'⟩ := (he x).mp hx
  obtain ⟨c,d,hy'⟩ := (he _).mp hy
  by_cases hb : (b : ℝ) = 0
  · have hxa : x = (a : ℝ) := by simpa only [hb,zero_mul,add_zero] using hx'
    have hh := scalar_mem (1/a) hy
    push_cast at hh
    rwa [← hxa, one_div, inv_mul_cancel_left₀ hn] at hh
  exact (he _).mpr (remove_product (a := b) (b := a) (c := c) (d := d) hu hq hb
    (by rw [add_comm _ (a : ℝ), ← hx', hy']))

/-- The circumcenter of a noncollinear triple stays in the same field. -/
theorem center_in_space {V : Submodule ℚ ℝ} (hV : 1 ∈ V)
    (hmul : ∀ x ∈ V, ∀ y ∈ V, x*y ∈ V)
    (hdiv : ∀ x ∈ V, x ≠ 0 → ∀ y : ℝ, x*y ∈ V → y ∈ V)
    {x y z t : ℝ²} (hx : ∀ j, x j ∈ V) (hy : ∀ j, y j ∈ V) (hz : ∀ j, z j ∈ V)
    (hdet : (x 0-y 0)*(z 1-y 1) - (x 1-y 1)*(z 0-y 0) ≠ 0)
    (he : dist t x = dist t y) (hf : dist t z = dist t y) :
    ∀ j, t j ∈ V := by
  have hnorm (p : ℝ²) (hp : ∀ j, p j ∈ V) : p 0^2+p 1^2 ∈ V := by
    rw [sq,sq]
    exact V.add_mem (hmul _ (hp 0) _ (hp 0)) (hmul _ (hp 1) _ (hp 1))
  have hline (p : ℝ²) (hp : ∀ j, p j ∈ V) (h : dist t p = dist t y) :
      2*(p 0-y 0)*t 0 + 2*(p 1-y 1)*t 1 ∈ V := by
    have hh := congrArg (fun r : ℝ ↦ r^2) h
    rw [dist_sq_coord,dist_sq_coord] at hh
    convert V.sub_mem (hnorm _ hp) (hnorm _ hy) using 1
    linarith only [hh]
  have ha := V.sub_mem (hx 0) (hy 0)
  have hb := V.sub_mem (hx 1) (hy 1)
  have hc := V.sub_mem (hz 0) (hy 0)
  have hd := V.sub_mem (hz 1) (hy 1)
  have hd' := hmul _ (show (2 : ℝ) ∈ V by simpa using rational_mem hV 2) _
    (V.sub_mem (hmul _ ha _ hd) (hmul _ hb _ hc))
  have h₁ := hline x hx he
  have h₂ := hline z hz hf
  intro j
  apply hdiv _ hd' (mul_ne_zero two_ne_zero hdet)
  fin_cases j
  · convert V.sub_mem (hmul _ hd _ h₁) (hmul _ hb _ h₂) using 1
    change _ * t 0 = _
    ring
  · convert V.sub_mem (hmul _ ha _ h₂) (hmul _ hc _ h₁) using 1
    change _ * t 1 = _
    ring

/-- A single point outside the field sees at most two of the other
vertices on each circle, hence already has enough distinct distances. -/
theorem no_exception {m : ℕ} (p : Fin (2*m) → ℝ²) (hp : Function.Injective p)
    (hc : IsCcwConvexPolygon p) (A B : Finset (Fin (2*m))) (ha : A.card = m)
    (hb : B = univ \ A) (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j)
    (hbad : ∀ i, (univ.image (fun j ↦ dist (p i) (p j))).card ≤ m)
    {u : ℝ} (hu : ¬∃ r : ℚ, (r : ℝ) = u) (hs : ∃ q : ℚ, u^2 = (q : ℝ))
    (hcount : m ≤ (B.filter (fun z ↦ ∀ k, ∃ a b : ℚ, p z k = a+b*u)).card + 1) :
    ∀ z k, ∃ a b : ℚ, p z k = a+b*u := by
  obtain ⟨V,hV,hspan,hmul,hdiv⟩ := radical_space hu hs
  let Q := B.filter (fun z ↦ ∀ k, ∃ a b : ℚ, p z k = a+b*u)
  let S := A ∪ Q
  have hd : Disjoint A Q := by
    refine disjoint_left.mpr ?_
    intro z hz h
    have hzB := (mem_filter.mp h).1
    rw [hb] at hzB
    exact (mem_sdiff.mp hzB).2 hz
  have hcard : S.card = m + Q.card := by unfold S; rw [card_union_of_disjoint hd,ha]
  change m ≤ Q.card + 1 at hcount
  have hin (x : Fin (2*m)) (hx : x ∈ S) (k : Fin 2) : p x k ∈ V := by
    rcases mem_union.mp hx with h | h
    · obtain ⟨q,hq⟩ := hr x h k
      rw [← hq]
      exact rational_mem hV q
    exact (hspan _).mpr ((mem_filter.mp h).2 k)
  intro z k
  apply (hspan _).mp
  by_contra hn
  let f := fun j ↦ dist (p z) (p j)
  have hpin (r : ℝ) : (S.filter (fun x ↦ f x = r)).card ≤ 2 := by
    by_contra! h
    obtain ⟨x,y,w,hx,hy,hw,hxy,hxw,hyw⟩ := two_lt_card_iff.mp h
    rw [mem_filter] at hx hy hw
    exact hn (center_in_space hV hmul hdiv (hin x hx.1) (hin y hy.1) (hin w hw.1)
      (nonzero_area hc hxy hxw hyw) (hx.2.trans hy.2.symm) (hw.2.trans hy.2.symm) k)
  have hz : S.filter (fun x ↦ f x ∈ ({z} : Finset _).image f) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x h
    obtain ⟨hx,he⟩ := mem_filter.mp h
    rw [image_singleton,mem_singleton] at he
    have hzx : z = x := hp (dist_eq_zero.mp (he.trans (dist_self _)))
    exact hn (hzx.symm ▸ hin x hx k)
  have h := pair_pin {z} S f hpin
  rw [hz,card_empty,image_singleton,card_singleton] at h
  have hle := (card_le_card (image_mono f (subset_univ ({z} ∪ S)))).trans (hbad z)
  omega

theorem exterior_bisectors {m : ℕ} (p : Fin (2*m) → ℝ²) (hp : Function.Injective p)
    (A B : Finset (Fin (2*m))) (ha : A.card = m) (hb : B = univ \ A)
    (hbad : ∀ i, (univ.image (fun j ↦ dist (p i) (p j))).card ≤ m) :
    ∀ z ∈ B, ∃ i ∈ A, ∃ j ∈ A, i ≠ j ∧ dist (p z) (p i) = dist (p z) (p j) := by
  let d := fun i j ↦ dist (p i) (p j)
  rw [hb]
  intro z hz
  by_contra! h
  have hinj : Set.InjOn (d z) (↑A : Set (Fin (2*m))) := by
    intro i hi j hj he
    exact by_contra fun hn ↦ h i hi j hj hn he
  have hzero : d z z ∉ A.image (d z) := by
    rintro h
    obtain ⟨i,hi,he⟩ := mem_image.mp h
    have hiz : i = z := hp (dist_eq_zero.mp (he.trans (dist_self _))).symm
    exact (mem_sdiff.mp hz).2 (hiz ▸ hi)
  have hle := card_le_card (image_mono (d z) (subset_univ (insert z A)))
  rw [image_insert, card_insert_of_notMem hzero, card_image_iff.mpr hinj, ha] at hle
  exact (hbad z).not_gt hle

/-- All vertices of a half-rational counterexample have coordinates
in one real quadratic field. -/
theorem quadratic_obstruction {m : ℕ} (hm : 7 ≤ m) (p : Fin (2*m) → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (ha : (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card = m)
    (hbad : ∀ i, (univ.image (fun j ↦ dist (p i) (p j))).card ≤ m) :
    (∃ u : ℝ, (¬∃ r : ℚ, (r : ℝ) = u) ∧ (∃ q : ℚ, u^2 = (q : ℝ)) ∧
    ∀ z k, ∃ a b : ℚ, p z k = a+b*u) := by
  let A := univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
  let B := univ \ A
  change A.card = m at ha
  have hr (i : Fin (2*m)) (hi : i ∈ A) := (mem_filter.mp hi).2
  have ho : ∀ i ∈ B, ¬∀ j, ∃ q : ℚ, (q : ℝ) = p i j :=
    fun i hi h ↦ (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i,h⟩)
  have hties := exterior_bisectors p hp A B ha rfl hbad
  obtain ⟨u,hn,hs,hh⟩ := quadratic_concentration hm p hp hc A B ha rfl hr ho hbad hties (by
    intro V hV k
    by_contra! h
    obtain ⟨i,_,hi⟩ := linear_split hm p hp hc ha V hV (by
      change m+2 ≤ k ∧ k+2 ≤ 2*m
      omega)
    exact (hbad i).not_gt hi)
  exact ⟨u,hn,hs,no_exception p hp hc A B ha rfl hr hbad hn hs hh⟩

theorem half_case (h₁ : H1) : ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
    Function.Injective p → IsCcwConvexPolygon p →
    (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card = m →
    ∃ i, m < (univ.image (fun j ↦ dist (p i) (p j))).card := by
  intro m hm hz p hp hc ha
  let A := univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
  let B := univ \ A
  change A.card = m at ha
  by_contra! hbad
  have hties := exterior_bisectors p hp A B ha rfl hbad
  obtain ⟨i,hi⟩ := h₁ m hm p hp hc ha hties (by
    intro X hXB hx hx'
    by_contra! hn
    obtain ⟨k,_,hk⟩ := separated m hm p hp hc ha X hXB hx hx' hn
    exact (hbad k).not_gt hk) (quadratic_obstruction hm p hp hc ha hbad)
  exact (hbad i).not_gt hi

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm hz p hp hc hzero htrip R L hcut hcore _
  by_contra! hbad
  obtain ⟨i, hi⟩ := h₂ m hm p hp hc hzero htrip hcut hcore (by
    intro q hq hcc he
    have low (k : Fin (2*m)) :
        (univ.image (fun j ↦ dist (q k) (q j))).card ≤ m :=
      (tie_count univ (fun j ↦ dist (p k) (p j)) (fun j ↦ dist (q k) (q j)) (he k)).trans
        (hbad k)
    constructor
    · by_contra! hh
      rcases eq_or_lt_of_le hh with heq | hlt
      · obtain ⟨k, hk⟩ := half_case h₁ m hm q hq hcc heq.symm
        exact (low k).not_gt hk
      · obtain ⟨k, _, hk⟩ := majority (2*m) (by omega) q hq hcc (by omega)
        have := low k
        omega
    · intro c r
      by_contra! hh
      obtain ⟨k, hk⟩ := CircleCore.three_exceptions (n := 2*m) (by omega)
        q hq c r (by omega)
      have hd := diagonal_count q hq k
      have := low k
      omega)
  exact (hbad i).not_gt hi

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1_H2_R1

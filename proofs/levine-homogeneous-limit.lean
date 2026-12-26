import OMAStatements.S_levine_homogeneous_limit
import Mathlib

/-!
The asymptotic argument runs in a model of homogeneous words: a sign for the exponents, a sign for the letters and
the list of absolute values of the letters. The last section identifies this model with the free group of the
statement and its canonical profiles with those of the statement.

Credit: @JJYYY-JJY
-/

namespace LevineMallows

open Set MeasureTheory Filter
open scoped Topology Interval

/-- A homogeneous integer word has one exponent sign and one letter sign. -/
structure Word where
  negExp : Bool
  negBase : Bool
  letters : List ℕ

def deploy (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: rest => List.replicate a i ++ deploy (i + 1) rest

def Word.step (w : Word) : Word :=
  ⟨xor w.negExp w.negBase, w.negExp,
    (deploy (if w.negExp then 0 else 1) w.letters).reverse⟩

def Word.signedLength (w : Word) : ℤ :=
  if w.negExp then -(w.letters.length : ℤ) else (w.letters.length : ℤ)

def levine (w : Word) (n : ℕ) : ℤ := ((Word.step^[n]) w).signedLength

noncomputable def area (f : ℝ → ℝ) : ℝ := ∫ x in 0..1, f x

/-- The normalized tail integral of the inverse of a decreasing profile. -/
noncomputable def transform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in 0..1, max (f t - max x 0) 0) / area f

noncomputable def linearProfile (x : ℝ) : ℝ := max (1 - max x 0) 0

/-- Mallows's constant is the infimum of the canonical continuous areas. -/
noncomputable def mallows : ℝ :=
  sInf (Set.range fun n : ℕ ↦ area ((transform^[n]) linearProfile))

private def unitI : Set ℝ := Icc 0 1

private theorem unit_zero : (0 : ℝ) ∈ unitI := ⟨le_rfl, zero_le_one⟩

private theorem unit_one : (1 : ℝ) ∈ unitI := ⟨zero_le_one, le_rfl⟩

private theorem between_unit {a b x : ℝ} (ha : a ∈ unitI) (hb : b ∈ unitI)
    (hx : x ∈ Icc a b) : x ∈ unitI :=
  ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩

private theorem anti_integrable {f : ℝ → ℝ} (hf : AntitoneOn f unitI)
    {a b : ℝ} (ha : a ∈ unitI) (hb : b ∈ unitI) : IntervalIntegrable f volume a b := by
  refine AntitoneOn.intervalIntegrable (hf.mono ?_)
  intro x hx
  exact ⟨(le_min ha.1 hb.1).trans hx.1, hx.2.trans (max_le ha.2 hb.2)⟩

private structure Profile where
  f : ℝ → ℝ
  anti : AntitoneOn f unitI
  range : ∀ x ∈ unitI, f x ∈ unitI
  pos : 0 < area f

private noncomputable def excess (p : Profile) (x t : ℝ) : ℝ := max (p.f t - x) 0

private theorem Profile.int (p : Profile) {a b : ℝ} (ha : a ∈ unitI) (hb : b ∈ unitI) :
    IntervalIntegrable p.f volume a b :=
  anti_integrable p.anti ha hb

private theorem Profile.excess_anti (p : Profile) (x : ℝ) : AntitoneOn (excess p x) unitI := by
  intro a ha b hb hab
  exact max_le_max_right _ (sub_le_sub_right (p.anti ha hb hab) _)

private theorem Profile.excess_int (p : Profile) (x : ℝ)
    {a b : ℝ} (ha : a ∈ unitI) (hb : b ∈ unitI) :
    IntervalIntegrable (excess p x) volume a b :=
  anti_integrable (p.excess_anti x) ha hb

private theorem Profile.area_le_one (p : Profile) : area p.f ≤ 1 := by
  have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (p.int unit_zero unit_one) (intervalIntegrable_const (c := (1 : ℝ)))
    (fun t ht ↦ (p.range t ht).2)
  simpa [area] using h

private theorem transform_eq (p : Profile) {x : ℝ} (hx : 0 ≤ x) :
    transform p.f x = (∫ t in 0..1, excess p x t) / area p.f := by
  simp only [transform, excess, max_eq_left hx]

private theorem transform_one_left (p : Profile) {x : ℝ} (hx : x ≤ 0) :
    transform p.f x = 1 := by
  unfold transform
  rw [max_eq_right hx]
  have he : (∫ t in 0..1, max (p.f t - 0) 0) = area p.f := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ unitI := by simpa [unitI, uIcc_of_le zero_le_one] using ht
    simp only [sub_zero, max_eq_left (p.range t ht').1]
  rw [he, div_self p.pos.ne']

private theorem transform_zero_right (p : Profile) {x : ℝ} (hx : 1 ≤ x) :
    transform p.f x = 0 := by
  rw [transform_eq p (zero_le_one.trans hx)]
  have he : (∫ t in 0..1, excess p x t) = ∫ _ : ℝ in 0..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ unitI := by simpa [unitI, uIcc_of_le zero_le_one] using ht
    exact max_eq_right (sub_nonpos.mpr ((p.range t ht').2.trans hx))
  rw [he]
  simp

private theorem transform_anti (p : Profile) : Antitone (transform p.f) := by
  intro x y hxy
  unfold transform
  apply div_le_div_of_nonneg_right _ p.pos.le
  apply intervalIntegral.integral_mono_on zero_le_one
    (p.excess_int _ unit_zero unit_one) (p.excess_int _ unit_zero unit_one)
  intro t _
  exact max_le_max_right _ (sub_le_sub_left (max_le_max_right _ hxy) _)

private theorem transform_range (p : Profile) (x : ℝ) : transform p.f x ∈ unitI := by
  refine ⟨?_, ?_⟩
  · rcases le_total x 1 with hx | hx
    · simpa [transform_zero_right p (le_refl 1)] using transform_anti p hx
    · simp [transform_zero_right p hx]
  · rcases le_total x 0 with hx | hx
    · simp [transform_one_left p hx]
    · simpa [transform_one_left p (le_refl 0)] using transform_anti p hx

private theorem transform_convex (p : Profile) : ConvexOn ℝ (Ici 0) (transform p.f) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  simp only [smul_eq_mul]
  rw [transform_eq p hz, transform_eq p hx, transform_eq p hy,
    ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ p.pos.le
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((p.excess_int x unit_zero unit_one).const_mul _)
      ((p.excess_int y unit_zero unit_one).const_mul _)]
  apply intervalIntegral.integral_mono_on zero_le_one
    (p.excess_int _ unit_zero unit_one)
    (((p.excess_int _ unit_zero unit_one).const_mul _).add
      ((p.excess_int _ unit_zero unit_one).const_mul _))
  intro t ht
  change max (p.f t - (a * x + b * y)) 0 ≤ a * max (p.f t - x) 0 + b * max (p.f t - y) 0
  apply max_le
  · calc
      _ = a * (p.f t - x) + b * (p.f t - y) := by nlinarith [congrArg (· * p.f t) hab]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

private theorem transform_sub_bound (p : Profile) {x y : ℝ} (hxy : x ≤ y) :
    transform p.f x - transform p.f y ≤ (y - x) / area p.f := by
  have hmax : max y 0 - max x 0 ≤ y - x := by
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_left (hx.trans hxy)]
    · rcases le_total y 0 with hy | hy
      · rw [max_eq_right hx, max_eq_right hy, sub_self]
        exact sub_nonneg.mpr hxy
      · rw [max_eq_left hy, max_eq_right hx]
        linarith
  change (∫ t in 0..1, excess p (max x 0) t) / area p.f -
      (∫ t in 0..1, excess p (max y 0) t) / area p.f ≤ _
  rw [← sub_div, div_le_div_iff_of_pos_right p.pos,
    ← intervalIntegral.integral_sub (p.excess_int _ unit_zero unit_one)
      (p.excess_int _ unit_zero unit_one)]
  have hcomp := intervalIntegral.integral_mono_on zero_le_one
    ((p.excess_int (max x 0) unit_zero unit_one).sub (p.excess_int (max y 0) unit_zero unit_one))
    (intervalIntegrable_const (c := y - x)) (fun t ht ↦ ?_)
  · simpa using hcomp
  · change max (p.f t - max x 0) 0 - max (p.f t - max y 0) 0 ≤ y - x
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith [le_max_left (p.f t - max y 0) 0]
    · exact add_nonneg (sub_nonneg.mpr hxy) (le_max_right _ _)

private theorem transform_abs_bound (p : Profile) (x y : ℝ) :
    |transform p.f x - transform p.f y| ≤ |x - y| / area p.f := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (transform_anti p h)), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact transform_sub_bound p h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (transform_anti p h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact transform_sub_bound p h

private theorem transform_lipschitz (p : Profile) :
    LipschitzWith ⟨(area p.f)⁻¹, inv_nonneg.mpr p.pos.le⟩ (transform p.f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |transform p.f x - transform p.f y| ≤ (area p.f)⁻¹ * |x - y|
  simpa [div_eq_mul_inv, mul_comm] using transform_abs_bound p x y

private theorem transform_lower (p : Profile) {x : ℝ} (hx : 0 ≤ x) :
    1 - x / area p.f ≤ transform p.f x := by
  have hl := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    ((p.int unit_zero unit_one).sub (intervalIntegrable_const (c := x)))
    (p.excess_int x unit_zero unit_one) (fun t _ ↦ le_max_left _ _)
  rw [intervalIntegral.integral_sub (p.int unit_zero unit_one)
    (intervalIntegrable_const (c := x)), intervalIntegral.integral_const] at hl
  simp only [sub_zero, smul_eq_mul, one_mul] at hl
  have heq : 1 - x / area p.f = (area p.f - x) / area p.f := by
    rw [sub_div, div_self p.pos.ne']
  rw [heq, transform_eq p hx]
  exact div_le_div_of_nonneg_right hl p.pos.le

private theorem integrate_lower_rectangle {f : ℝ → ℝ} (hf : AntitoneOn f unitI)
    (hnon : ∀ x ∈ unitI, 0 ≤ f x) {r m : ℝ} (hr : r ∈ unitI)
    (h : ∀ x ∈ Icc 0 r, m ≤ f x) : r * m ≤ area f := by
  have hil := anti_integrable hf unit_zero hr
  have hir := anti_integrable hf hr unit_one
  have hl := intervalIntegral.integral_mono_on (μ := volume) hr.1
    (intervalIntegrable_const (c := m)) hil h
  rw [intervalIntegral.integral_const] at hl
  simp only [sub_zero, smul_eq_mul] at hl
  have hr' : 0 ≤ ∫ x in r..1, f x :=
    intervalIntegral.integral_nonneg hr.2 fun x hx ↦ hnon x (between_unit hr unit_one hx)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hil hir
  change _ ≤ ∫ x in 0..1, f x
  linarith

private theorem transform_area_lower (p : Profile) :
    area p.f / 4 ≤ area (transform p.f) := by
  let r := area p.f / 2
  have hr : r ∈ unitI := ⟨div_nonneg p.pos.le (by norm_num), by unfold r; linarith [p.area_le_one]⟩
  have h := integrate_lower_rectangle ((transform_anti p).antitoneOn unitI)
    (fun x _ ↦ (transform_range p x).1) hr (m := 1 / 2) fun x hx ↦ ?_
  · dsimp [r] at h
    linarith
  · have hdiv : x / area p.f ≤ 1 / 2 := (div_le_iff₀ p.pos).mpr (by
      dsimp [r] at hx
      linarith [hx.2])
    linarith [transform_lower p hx.1]

private noncomputable def Profile.next (p : Profile) : Profile :=
  ⟨transform p.f, (transform_anti p).antitoneOn unitI, fun x _ ↦ transform_range p x,
    (div_pos p.pos (by norm_num)).trans_le (transform_area_lower p)⟩

private theorem transform_area_from_slope (p : Profile) {a e : ℝ} (ha : a ∈ unitI)
    (he : e ≤ 1 / 4) (h : ∀ x ∈ unitI, 1 - x / a - e ≤ p.f x) :
    a / (64 * area p.f) ≤ area (transform p.f) := by
  by_cases h0 : a = 0
  · rw [h0, zero_div]
    exact p.next.pos.le
  have hapos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm h0)
  have hr : a / 4 ∈ unitI := ⟨by positivity, by linarith [ha.2]⟩
  have hsmall : (1 / 4 : ℝ) ∈ unitI := ⟨by norm_num, by norm_num⟩
  have hbound (x : ℝ) (hx : x ∈ Icc 0 (1 / 4 : ℝ)) :
      a / (16 * area p.f) ≤ transform p.f x := by
    rw [transform_eq p hx.1, ← div_div]
    apply div_le_div_of_nonneg_right _ p.pos.le
    have hh := integrate_lower_rectangle (p.excess_anti x) (fun t _ ↦ le_max_right (p.f t - x) 0)
      hr (m := 1 / 4) fun t ht ↦ ?_
    · linarith [show area (excess p x) = ∫ u in 0..1, excess p x u by rfl]
    · have ht' := between_unit unit_zero hr ht
      have hd : t / a ≤ 1 / 4 := (div_le_iff₀ hapos).mpr (by linarith [ht.2])
      exact (show (1 / 4 : ℝ) ≤ p.f t - x by linarith [h t ht', hx.2])
        |>.trans (le_max_left _ _)
  have hA := integrate_lower_rectangle ((transform_anti p).antitoneOn unitI)
    (fun x _ ↦ (transform_range p x).1) hsmall hbound
  calc
    a / (64 * area p.f) = (1 / 4 : ℝ) * (a / (16 * area p.f)) := by
      field_simp [p.pos.ne']
      ring
    _ ≤ _ := hA

private theorem transform_strict (p : Profile) (hc : ContinuousOn p.f unitI) (h0 : p.f 0 = 1) :
    StrictAntiOn (transform p.f) unitI := by
  intro x hx y hy hxy
  let z := (x + y) / 2
  have hz1 : z < 1 := by dsimp [z]; linarith [hy.2]
  have hxz : x < z := by dsimp [z]; linarith
  have hzy : z < y := by dsimp [z]; linarith
  obtain ⟨ε, hε, hnear⟩ :=
    Metric.continuousWithinAt_iff.mp (hc 0 unit_zero) (1 - z) (by linarith)
  let r := min (ε / 2) 1
  have hrpos : 0 < r := lt_min (by positivity) zero_lt_one
  have hr : r ∈ unitI := ⟨hrpos.le, min_le_right _ _⟩
  have hnear' (u : ℝ) (hu : u ∈ Icc 0 r) : z ≤ p.f u := by
    have hu' := between_unit unit_zero hr hu
    have hdist : dist u 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      have hn : r ≤ ε / 2 := min_le_left _ _
      linarith [hu.2]
    have hval := hnear hu' hdist
    rw [Real.dist_eq, h0] at hval
    linarith [neg_abs_le (p.f u - 1)]
  have hdif (u : ℝ) (hu : u ∈ Icc 0 r) : z - x ≤ excess p x u - excess p y u := by
    unfold excess
    rcases le_total (p.f u) y with hlow | hhigh
    · rw [max_eq_right (sub_nonpos.mpr hlow), sub_zero]
      exact (sub_le_sub_right (hnear' u hu) x).trans (le_max_left _ _)
    · rw [max_eq_left (sub_nonneg.mpr hhigh), max_eq_left (sub_nonneg.mpr (hxy.le.trans hhigh))]
      linarith
  have hleft := intervalIntegral.integral_mono_on (μ := volume) hr.1
    (intervalIntegrable_const (c := z - x))
    ((p.excess_int x unit_zero hr).sub (p.excess_int y unit_zero hr)) hdif
  have hright := intervalIntegral.integral_nonneg (μ := volume) hr.2
    (f := fun u ↦ excess p x u - excess p y u)
    (fun u _ ↦ sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_left hxy.le _)))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((p.excess_int x unit_zero hr).sub (p.excess_int y unit_zero hr))
    ((p.excess_int x hr unit_one).sub (p.excess_int y hr unit_one))
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hleft
  rw [transform_eq p hx.1, transform_eq p hy.1, div_lt_div_iff_of_pos_right p.pos]
  have hh : 0 < ∫ u in 0..1, excess p x u - excess p y u := by
    linarith [mul_pos hrpos (sub_pos.mpr hxz)]
  rw [intervalIntegral.integral_sub (p.excess_int x unit_zero unit_one)
    (p.excess_int y unit_zero unit_one)] at hh
  linarith

private structure Curve where
  p : Profile
  continuous : Continuous p.f
  one_left : ∀ x ≤ 0, p.f x = 1
  zero_right : ∀ x ≥ 1, p.f x = 0
  strict : StrictAntiOn p.f unitI

private theorem Curve.one (p : Curve) : p.p.f 0 = 1 := p.one_left 0 le_rfl

private theorem Curve.zero (p : Curve) : p.p.f 1 = 0 := p.zero_right 1 le_rfl

private theorem Curve.pos_of_lt_one (p : Curve) {x : ℝ} (hx : x < 1) : 0 < p.p.f x := by
  rcases le_total x 0 with hn | hn
  · rw [p.one_left x hn]
    norm_num
  · simpa only [p.zero] using p.strict ⟨hn, hx.le⟩ unit_one hx

private theorem Curve.nonneg (p : Curve) (x : ℝ) : 0 ≤ p.p.f x := by
  rcases le_total 1 x with h | h
  · simp [p.zero_right x h]
  · rcases le_total x 0 with h' | h'
    · simp [p.one_left x h']
    · exact (p.p.range x ⟨h', h⟩).1

private theorem Curve.anti_global (p : Curve) : Antitone p.p.f := by
  intro x y hxy
  rcases le_total y 0 with hy | hy
  · rw [p.one_left x (hxy.trans hy), p.one_left y hy]
  rcases le_total 1 x with hx | hx
  · rw [p.zero_right x hx, p.zero_right y (hx.trans hxy)]
  rcases le_total 1 y with hy' | hy'
  · rw [p.zero_right y hy']
    exact p.nonneg x
  rcases le_total x 0 with hx' | hx'
  · rw [p.one_left x hx']
    exact (p.p.range y ⟨hy, hy'⟩).2
  · exact p.p.anti ⟨hx', hx⟩ ⟨hy, hy'⟩ hxy

private noncomputable def Curve.next (p : Curve) : Curve :=
  ⟨p.p.next, (transform_lipschitz p.p).continuous, fun _ ↦ transform_one_left p.p,
    fun _ ↦ transform_zero_right p.p, transform_strict p.p p.continuous.continuousOn p.one⟩

private theorem Curve.bijective_on (p : Curve) :
    Function.Bijective (fun x : unitI ↦ (⟨p.p.f x, p.p.range x x.property⟩ : unitI)) := by
  constructor
  · intro a b hab
    exact Subtype.ext (p.strict.injOn a.property b.property (congrArg Subtype.val hab))
  · intro x
    have hx : x.val ∈ Icc (p.p.f 1) (p.p.f 0) := by
      rw [p.zero, p.one]
      exact x.property
    obtain ⟨y, hy, hyx⟩ := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num)
      p.continuous.continuousOn hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

private noncomputable def Curve.homeo (p : Curve) : unitI ≃ₜ unitI :=
  let e := Equiv.ofBijective _ p.bijective_on
  haveI : CompactSpace unitI := isCompact_iff_compactSpace.mp isCompact_Icc
  Continuous.homeoOfEquivCompactToT2 (f := e)
    ((p.continuous.comp continuous_subtype_val).subtype_mk _)

private noncomputable def clip (x : ℝ) : unitI :=
  ⟨min (max x 0) 1, ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

private noncomputable def Curve.inv (p : Curve) (x : ℝ) : ℝ :=
  (p.homeo.symm (clip x)).val

private theorem Curve.inv_continuous (p : Curve) : Continuous p.inv :=
  continuous_subtype_val.comp (p.homeo.symm.continuous.comp
    (((continuous_id.max continuous_const).min continuous_const).subtype_mk _))

private theorem Curve.inv_mem (p : Curve) (x : ℝ) : p.inv x ∈ unitI :=
  (p.homeo.symm (clip x)).property

private theorem Curve.apply_inv (p : Curve) {x : ℝ} (hx : x ∈ unitI) : p.p.f (p.inv x) = x := by
  have hh := congrArg Subtype.val (p.homeo.apply_symm_apply (clip x))
  change p.p.f (p.inv x) = min (max x 0) 1 at hh
  simpa [max_eq_left hx.1, min_eq_left hx.2] using hh

private theorem Curve.inv_left (p : Curve) {x : ℝ} (hx : x ≤ 0) : p.inv x = 1 := by
  have hh := congrArg Subtype.val (p.homeo.apply_symm_apply (clip x))
  change p.p.f (p.inv x) = min (max x 0) 1 at hh
  rw [max_eq_right hx, min_eq_left zero_le_one] at hh
  exact p.strict.injOn (p.inv_mem x) unit_one (hh.trans p.zero.symm)

private theorem Curve.inv_right (p : Curve) {x : ℝ} (hx : 1 ≤ x) : p.inv x = 0 := by
  have hh := congrArg Subtype.val (p.homeo.apply_symm_apply (clip x))
  change p.p.f (p.inv x) = min (max x 0) 1 at hh
  rw [max_eq_left (zero_le_one.trans hx), min_eq_right hx] at hh
  exact p.strict.injOn (p.inv_mem x) unit_zero (hh.trans p.one.symm)

private theorem Curve.lt_inv_iff (p : Curve) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y < p.inv x ↔ x < p.p.f y := by
  by_cases hx' : 1 ≤ x
  · rw [p.inv_right hx']
    have hfy := p.anti_global hy
    rw [p.one] at hfy
    exact iff_of_false (not_lt_of_ge hy) (not_lt_of_ge (hfy.trans hx'))
  by_cases hy' : 1 ≤ y
  · rw [p.zero_right y hy']
    exact iff_of_false (not_lt_of_ge ((p.inv_mem x).2.trans hy')) (not_lt_of_ge hx)
  have hxm : x ∈ unitI := ⟨hx, le_of_not_ge hx'⟩
  have hym : y ∈ unitI := ⟨hy, le_of_not_ge hy'⟩
  constructor
  · intro h
    have hh := p.strict hym (p.inv_mem x) h
    rwa [p.apply_inv hxm] at hh
  · intro h
    by_contra! h'
    have hh := p.p.anti (p.inv_mem x) hym h'
    rw [p.apply_inv hxm] at hh
    exact h.not_ge hh

private theorem Curve.inv_antitone_nonneg (p : Curve) : AntitoneOn p.inv (Ici 0) := by
  intro x hx y hy hxy
  by_contra! h
  have hh := (p.lt_inv_iff hy (p.inv_mem x).1).mp h
  have hnot := (p.lt_inv_iff hx (p.inv_mem x).1).not.mp (lt_irrefl _)
  linarith

private theorem Curve.inv_strict_pos (p : Curve) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hpos : 0 < p.inv x) : p.inv y < p.inv x := by
  have hy : 0 ≤ y := hx.trans hxy.le
  by_cases hy' : 1 ≤ y
  · rwa [p.inv_right hy']
  have hx' : x ∈ unitI := ⟨hx, hxy.le.trans (le_of_not_ge hy')⟩
  have hy'' : y ∈ unitI := ⟨hy, le_of_not_ge hy'⟩
  by_contra! h
  have hh := p.p.anti (p.inv_mem x) (p.inv_mem y) h
  rw [p.apply_inv hx', p.apply_inv hy''] at hh
  exact hxy.not_ge hh

private theorem excess_decrease (p : Profile) {x y : ℝ} (hxy : x ≤ y) (u : ℝ) :
    0 ≤ excess p x u - excess p y u ∧ excess p x u - excess p y u ≤ y - x := by
  constructor
  · exact sub_nonneg.mpr (max_le_max_right _ (sub_le_sub_left hxy _))
  · unfold excess
    rw [sub_le_iff_le_add]
    refine max_le (by linarith [le_max_left (p.f u - y) 0]) ?_
    exact add_nonneg (sub_nonneg.mpr hxy) (le_max_right _ _)

private theorem Curve.transform_secant (p : Curve) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    -p.inv x / area p.p.f ≤ slope (transform p.p.f) x y ∧
      slope (transform p.p.f) x y ≤ -p.inv y / area p.p.f := by
  let p0 := p.p
  let d (u : ℝ) := excess p0 x u - excess p0 y u
  have hd_ii {a b : ℝ} (ha : a ∈ unitI) (hb : b ∈ unitI) :
      IntervalIntegrable d volume a b :=
    (p0.excess_int x ha hb).sub (p0.excess_int y ha hb)
  have hupper : (∫ u in 0..1, d u) ≤ (y - x) * p.inv x := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hd_ii unit_zero (p.inv_mem x)) (hd_ii (p.inv_mem x) unit_one)
    have hleft := intervalIntegral.integral_mono_on (p.inv_mem x).1
      (hd_ii unit_zero (p.inv_mem x)) (intervalIntegrable_const (c := y - x))
      (fun u hu ↦ (excess_decrease p0 hxy.le u).2)
    have hright : (∫ u in p.inv x..1, d u) = 0 := by
      have hcomp :
          (∫ u in p.inv x..1, d u) = ∫ _ : ℝ in p.inv x..1, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        have hu' : u ∈ Icc (p.inv x) 1 := by simpa [uIcc_of_le (p.inv_mem x).2] using hu
        have hu0 := (p.inv_mem x).1.trans hu'.1
        have hf : p.p.f u ≤ x := le_of_not_gt fun h ↦ hu'.1.not_gt ((p.lt_inv_iff hx hu0).mpr h)
        dsimp [d, excess, p0]
        rw [max_eq_right (sub_nonpos.mpr hf), max_eq_right (sub_nonpos.mpr (hf.trans hxy.le)), sub_self]
      simpa using hcomp
    rw [intervalIntegral.integral_const] at hleft
    simp only [sub_zero, smul_eq_mul] at hleft
    linarith
  have hlower : (y - x) * p.inv y ≤ ∫ u in 0..1, d u := by
    by_cases hy1 : y ≤ 1
    · have hym : y ∈ unitI := ⟨hx.trans hxy.le, hy1⟩
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hd_ii unit_zero (p.inv_mem y)) (hd_ii (p.inv_mem y) unit_one)
      have hleft := intervalIntegral.integral_mono_on (p.inv_mem y).1
        (intervalIntegrable_const (c := y - x)) (hd_ii unit_zero (p.inv_mem y))
        (fun u hu ↦ ?_)
      · rw [intervalIntegral.integral_const] at hleft
        simp only [sub_zero, smul_eq_mul] at hleft
        have hright := intervalIntegral.integral_nonneg (μ := volume) (p.inv_mem y).2
          fun u _ ↦ (excess_decrease p0 hxy.le u).1
        linarith
      · have hfu := p.p.anti (between_unit unit_zero (p.inv_mem y) hu) (p.inv_mem y) hu.2
        rw [p.apply_inv hym] at hfu
        dsimp only [d, excess, p0]
        rw [max_eq_left (sub_nonneg.mpr hfu), max_eq_left (sub_nonneg.mpr (hxy.le.trans hfu))]
        linarith
    · rw [p.inv_right (le_of_not_ge hy1), mul_zero]
      exact intervalIntegral.integral_nonneg (μ := volume) zero_le_one
        fun u _ ↦ (excess_decrease p0 hxy.le u).1
  have hEq : transform p.p.f x - transform p.p.f y = (∫ u in 0..1, d u) / area p.p.f := by
    rw [transform_eq p.p hx, transform_eq p.p (hx.trans hxy.le), ← sub_div]
    unfold d
    rw [intervalIntegral.integral_sub (p0.excess_int x unit_zero unit_one)
      (p0.excess_int y unit_zero unit_one)]
  have hEq' : slope (transform p.p.f) x y =
      -(∫ u in 0..1, d u) / (area p.p.f * (y - x)) := by
    rw [slope_def_field]
    have hrev : transform p.p.f y - transform p.p.f x =
        -(∫ u in 0..1, d u) / area p.p.f := by
      rw [neg_div, ← hEq]
      ring
    rw [hrev, div_div]
  rw [hEq']
  have hdpos := mul_pos p.p.pos (sub_pos.mpr hxy)
  constructor
  · apply (le_div_iff₀ hdpos).mpr
    calc
      _ = -(y - x) * p.inv x := by field_simp [p.p.pos.ne']
      _ ≤ _ := by linarith
  · apply (div_le_iff₀ hdpos).mpr
    calc
      _ ≤ -(y - x) * p.inv y := by linarith
      _ = _ := by field_simp [p.p.pos.ne']

private theorem Curve.transform_deriv (p : Curve) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (transform p.p.f) (-p.inv x / area p.p.f) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  let d (y : ℝ) := -p.inv y / area p.p.f
  have hc : Continuous d := p.inv_continuous.neg.div_const _
  have hd : Tendsto d (𝓝[≠] x) (𝓝 (d x)) :=
    hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hconst : Tendsto (fun _ : ℝ ↦ d x) (𝓝[≠] x) (𝓝 (d x)) := tendsto_const_nhds
  have hl : Tendsto (fun y ↦ min (d x) (d y)) (𝓝[≠] x) (𝓝 (d x)) := by
    simpa using (hconst.min hd)
  have hu : Tendsto (fun y ↦ max (d x) (d y)) (𝓝[≠] x) (𝓝 (d x)) := by
    simpa using (hconst.max hd)
  have hpos : ∀ᶠ y in 𝓝[≠] x, 0 < y := nhdsWithin_le_nhds (eventually_gt_nhds hx)
  have hne : ∀ᶠ y in 𝓝[≠] x, y ≠ x := self_mem_nhdsWithin
  have hbounds : ∀ᶠ y in 𝓝[≠] x,
      min (d x) (d y) ≤ slope (transform p.p.f) x y ∧
      slope (transform p.p.f) x y ≤ max (d x) (d y) := by
    filter_upwards [hpos, hne] with y hy hxy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [slope_comm]
      have hh := p.transform_secant hy.le hlt
      exact ⟨(min_le_right _ _).trans hh.1, hh.2.trans (le_max_left _ _)⟩
    · have hh := p.transform_secant hx.le hgt
      exact ⟨(min_le_left _ _).trans hh.1, hh.2.trans (le_max_right _ _)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hbounds.mono fun _ h ↦ h.1) (hbounds.mono fun _ h ↦ h.2)

private def signAt (s : Bool) (x : ℝ) : Prop := if s then 0 < x else x < 0

private def Crossing (f g : ℝ → ℝ) : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → ∀ (s : Bool) (x₀ x₁ x₂ x₃ : ℝ),
    0 ≤ x₀ → x₀ < x₁ → x₁ < x₂ → x₂ < x₃ →
    signAt s (f (a * x₀) - b * g x₀) →
    signAt (!s) (f (a * x₁) - b * g x₁) →
    signAt s (f (a * x₂) - b * g x₂) →
    signAt (!s) (f (a * x₃) - b * g x₃) → False

private theorem Curve.crossing_inv {p q : Curve} (h : Crossing p.p.f q.p.f) :
    Crossing p.inv q.inv := by
  intro a b ha hb s x₀ x₁ x₂ x₃ hx₀ h₀₁ h₁₂ h₂₃ h₀ h₁ h₂ h₃
  have hx₁ := hx₀.trans h₀₁.le
  have hx₂ := hx₁.trans h₁₂.le
  have hx₃ := hx₂.trans h₂₃.le
  let m (x : ℝ) := (p.inv (a * x) / b + q.inv x) / 2
  have hm (x : ℝ) : 0 ≤ m x :=
    div_nonneg (add_nonneg (div_nonneg (p.inv_mem _).1 hb.le) (q.inv_mem _).1) (by norm_num)
  have hm_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (r : Bool)
      (hr : signAt r (p.inv (a * x) - b * q.inv x)) : m y < m x := by
    have hax := mul_nonneg ha.le hx
    have haxy := mul_lt_mul_of_pos_left hxy ha
    have hp := p.inv_antitone_nonneg hax (hax.trans haxy.le) haxy.le
    have hq := q.inv_antitone_nonneg hx (hx.trans hxy.le) hxy.le
    dsimp [m]
    cases r
    · have hr' : p.inv (a * x) < b * q.inv x := sub_neg.mp hr
      have hpos : 0 < q.inv x := (mul_pos_iff_of_pos_left hb).mp ((p.inv_mem _).1.trans_lt hr')
      linarith [div_le_div_of_nonneg_right hp hb.le, q.inv_strict_pos hx hxy hpos]
    · have hr' : b * q.inv x < p.inv (a * x) := sub_pos.mp hr
      have hpos := (mul_nonneg hb.le (q.inv_mem x).1).trans_lt hr'
      linarith [div_lt_div_of_pos_right (p.inv_strict_pos hax haxy hpos) hb]
  have hs {x : ℝ} (hx : 0 ≤ x) (r : Bool)
      (hr : signAt r (p.inv (a * x) - b * q.inv x)) :
      signAt r (p.p.f (b * m x) - a * q.p.f (m x)) := by
    have hax := mul_nonneg ha.le hx
    have hbm := mul_nonneg hb.le (hm x)
    cases r
    · have hr' : p.inv (a * x) < b * q.inv x := sub_neg.mp hr
      have hl : p.inv (a * x) / b < q.inv x := (div_lt_iff₀ hb).mpr (by simpa [mul_comm] using hr')
      have hmq : m x < q.inv x := by dsimp [m]; linarith
      have hmp : p.inv (a * x) ≤ b * m x := by
        have hl' : p.inv (a * x) / b ≤ m x := by dsimp [m]; linarith
        simpa [mul_comm] using (div_le_iff₀ hb).mp hl'
      have hp := le_of_not_gt fun h ↦ hmp.not_gt ((p.lt_inv_iff hax hbm).mpr h)
      have hq := (q.lt_inv_iff hx (hm x)).mp hmq
      exact sub_neg.mpr (hp.trans_lt (mul_lt_mul_of_pos_left hq ha))
    · have hr' : b * q.inv x < p.inv (a * x) := sub_pos.mp hr
      have hl : q.inv x < p.inv (a * x) / b := (lt_div_iff₀ hb).mpr (by simpa [mul_comm] using hr')
      have hmq : q.inv x ≤ m x := by dsimp [m]; linarith
      have hmp : b * m x < p.inv (a * x) := by
        have hl' : m x < p.inv (a * x) / b := by dsimp [m]; linarith
        simpa [mul_comm] using (lt_div_iff₀ hb).mp hl'
      have hp := (p.lt_inv_iff hax hbm).mp hmp
      have hq := le_of_not_gt fun h ↦ hmq.not_gt ((q.lt_inv_iff hx (hm x)).mpr h)
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_left hq ha.le).trans_lt hp)
  exact h b a hb ha (!s) (m x₃) (m x₂) (m x₁) (m x₀) (hm x₃)
    (hm_lt hx₂ h₂₃ s h₂) (hm_lt hx₁ h₁₂ (!s) h₁) (hm_lt hx₀ h₀₁ s h₀)
    (hs hx₃ (!s) h₃) (by simpa using hs hx₂ s h₂)
    (hs hx₁ (!s) h₁) (by simpa using hs hx₀ s h₀)

private theorem exists_mvt {f d : ℝ → ℝ} (hc : Continuous f)
    (hd : ∀ x > 0, HasDerivAt f (d x) x) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∃ z ∈ Ioo x y, d z = (f y - f x) / (y - x) :=
  exists_hasDerivAt_eq_slope f d hxy hc.continuousOn
    (fun z hz ↦ hd z (hx.trans_lt hz.1))

private theorem Curve.crossing_next {p q : Curve} (h : Crossing p.p.f q.p.f) :
    Crossing p.next.p.f q.next.p.f := by
  intro a b ha hb s x₀ x₁ x₂ x₃ hx₀ h₀₁ h₁₂ h₂₃ h₀ h₁ h₂ h₃
  let H (x : ℝ) := p.next.p.f (a * x) - b * q.next.p.f x
  let c := a / area p.p.f
  let e := b / area q.p.f / c
  let G (x : ℝ) := p.inv (a * x) - e * q.inv x
  have hc : 0 < c := div_pos ha p.p.pos
  have he : 0 < e := div_pos (div_pos hb q.p.pos) hc
  have hH : Continuous H :=
    (p.next.continuous.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul q.next.continuous)
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt H (-c * G x) x := by
    have hp := (p.transform_deriv (mul_pos ha hx)).comp x
      ((hasDerivAt_id x).const_mul a)
    have hq := (q.transform_deriv hx).const_mul b
    have hcoef : -c * G x =
        (-p.inv (a * x) / area p.p.f) * a - b * (-q.inv x / area q.p.f) := by
      dsimp [c, G, e]
      field_simp [ha.ne', p.p.pos.ne', q.p.pos.ne']
      ring
    have hfun : H = (transform p.p.f ∘ (fun y : ℝ ↦ a * y)) - (fun y ↦ b * transform q.p.f y) := by
      funext y
      rfl
    rw [hcoef, hfun]
    simpa only [mul_one] using hp.sub hq
  let x₄ := max x₃ (max 1 (1 / a)) + 1
  have h₃₄ : x₃ < x₄ := by dsimp [x₄]; linarith [le_max_left x₃ (max 1 (1 / a))]
  have hx₄a : 1 ≤ a * x₄ := by
    have hxa : 1 / a ≤ x₄ := by
      dsimp [x₄]
      linarith [le_max_right x₃ (max 1 (1 / a)), le_max_right (1 : ℝ) (1 / a)]
    simpa [mul_comm] using (div_le_iff₀ ha).mp hxa
  have hx₄b : 1 ≤ x₄ := by
    dsimp [x₄]
    linarith [le_max_right x₃ (max 1 (1 / a)), le_max_left (1 : ℝ) (1 / a)]
  have h₄ : H x₄ = 0 := by simp [H, p.next.zero_right _ hx₄a, q.next.zero_right _ hx₄b]
  have hex {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (r : Bool)
      (hxy' : signAt (!r) (H y - H x)) : ∃ z ∈ Ioo x y, signAt r (G z) := by
    obtain ⟨z, hz, hh⟩ := exists_mvt hH hD hx hxy
    have hden := sub_pos.mpr hxy
    refine ⟨z, hz, ?_⟩
    cases r
    · change G z < 0
      by_contra! hg
      have ht := div_pos (show 0 < H y - H x from hxy') hden
      exact ht.not_ge (hh ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hg)
    · change 0 < G z
      by_contra! hg
      have ht := div_neg_of_neg_of_pos (show H y - H x < 0 from hxy') hden
      exact ht.not_ge (hh ▸ mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc.le) hg)
  have hdiff {x y : ℝ} (r : Bool) (hp : signAt r (H x)) (hq : signAt (!r) (H y)) :
      signAt (!r) (H y - H x) := by
    cases r
    · exact sub_pos.mpr ((show H x < 0 from hp).trans (show 0 < H y from hq))
    · exact sub_neg.mpr ((show H y < 0 from hq).trans (show 0 < H x from hp))
  obtain ⟨z₀, hz₀, g₀⟩ := hex hx₀ h₀₁ s (hdiff s h₀ h₁)
  obtain ⟨z₁, hz₁, g₁⟩ := hex (hx₀.trans h₀₁.le) h₁₂ (!s)
    (hdiff (!s) h₁ (by simpa using h₂))
  obtain ⟨z₂, hz₂, g₂⟩ := hex (hx₀.trans (h₀₁.le.trans h₁₂.le)) h₂₃ s (hdiff s h₂ h₃)
  obtain ⟨z₃, hz₃, g₃⟩ := hex (hx₀.trans (h₀₁.le.trans (h₁₂.le.trans h₂₃.le))) h₃₄ (!s)
    (by rw [h₄, zero_sub]; cases s <;> simp [signAt] at * <;> linarith)
  exact Curve.crossing_inv h a e ha he s z₀ z₁ z₂ z₃ (hx₀.trans hz₀.1.le)
    (hz₀.2.trans hz₁.1) (hz₁.2.trans hz₂.1) (hz₂.2.trans hz₃.1) g₀ g₁ g₂ g₃

private def Dominates (f g : ℝ → ℝ) : Prop :=
  (∀ x ∈ unitI, g x ≤ f x) ∧ Crossing f g

private theorem strict_area {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ x ∈ unitI, g x ≤ f x) (hlt : ∃ x ∈ unitI, g x < f x) :
    area g < area f :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    hg.continuousOn hf.continuousOn (fun x hx ↦ hle x ⟨hx.1.le, hx.2⟩) hlt

private theorem gt_near {P : ℝ → Prop} {x : ℝ} (h : ∀ᶠ y in 𝓝 x, P y) :
    ∃ y > x, P y := by
  have hx : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
  exact (hx.and (nhdsWithin_le_nhds h)).exists

private theorem Curve.dominates_next {p q : Curve} (h : Dominates p.p.f q.p.f) :
    Dominates p.next.p.f q.next.p.f := by
  refine ⟨?_, Curve.crossing_next h.2⟩
  by_cases heq : ∀ x ∈ unitI, q.p.f x = p.p.f x
  · have heq' : q.p.f = p.p.f := by
      funext x
      rcases le_or_gt x 0 with hx | hx
      · rw [p.one_left x hx, q.one_left x hx]
      rcases le_or_gt 1 x with hx' | hx'
      · rw [p.zero_right x hx', q.zero_right x hx']
      exact heq x ⟨hx.le, hx'.le⟩
    intro x _
    change transform q.p.f x ≤ transform p.p.f x
    rw [heq']
  have harea : area q.p.f < area p.p.f := by
    push Not at heq
    obtain ⟨x, hx, hne⟩ := heq
    exact strict_area p.continuous q.continuous h.1 ⟨x, hx, lt_of_le_of_ne (h.1 x hx) hne⟩
  let b := area p.p.f / area q.p.f
  let D (x : ℝ) := p.inv x - b * q.inv x
  have hb : 1 < b := by
    dsimp [b]
    exact (one_lt_div q.p.pos).mpr harea
  have hb0 := zero_lt_one.trans hb
  have hD0 : D 0 < 0 := by
    dsimp [D]
    rw [p.inv_left le_rfl, q.inv_left le_rfl, mul_one]
    linarith
  have hnoswitch (x y : ℝ) (hx : 0 < x) (hxy : x < y) (hpx : 0 < D x) (hny : D y < 0) : False := by
    let F (c t : ℝ) := p.inv t - b * q.inv (c * t)
    have hcF (t : ℝ) : Continuous fun c ↦ F c t :=
      continuous_const.sub (continuous_const.mul (q.inv_continuous.comp (continuous_id.mul continuous_const)))
    have hyp : y < 1 := by
      by_contra! hy
      dsimp [D] at hny
      rw [p.inv_right hy, q.inv_right hy, mul_zero, sub_self] at hny
      exact (lt_irrefl 0) hny
    have hstart : F 1 x = D x := by simp [F, D]
    have hend : F 1 y = D y := by simp [F, D]
    have h1 : ∀ᶠ c in 𝓝 (1 : ℝ), 0 < F c x :=
      tendsto_const_nhds.eventually_lt (hcF x).continuousAt.tendsto (by rwa [hstart])
    have h2 : ∀ᶠ c in 𝓝 (1 : ℝ), F c y < 0 :=
      (hcF y).continuousAt.tendsto.eventually_lt tendsto_const_nhds (by rwa [hend])
    obtain ⟨c, hc, hcx, hcy⟩ := gt_near (h1.and h2)
    have hc0 : 0 < c := zero_lt_one.trans hc
    let z := (max y (1 / c) + 1) / 2
    have hlt : max y (1 / c) < 1 := max_lt hyp ((div_lt_iff₀ hc0).mpr (by simpa using hc))
    have hyz : y < z := by dsimp [z]; linarith [le_max_left y (1 / c)]
    have hzc : 1 ≤ c * z := by
      have hle : 1 / c ≤ z := by dsimp [z]; linarith [le_max_right y (1 / c)]
      simpa [mul_comm] using (div_le_iff₀ hc0).mp hle
    have hz1 : z < 1 := by dsimp [z]; linarith
    have hz0 := hx.le.trans (hxy.le.trans hyz.le)
    have hsz : 0 < F c z := by
      dsimp [F]
      rw [q.inv_right hzc, mul_zero, sub_zero]
      exact (p.lt_inv_iff hz0 le_rfl).mpr (p.one.symm ▸ hz1)
    have ha : 0 < 1 / c := div_pos zero_lt_one hc0
    have hcancel (t : ℝ) : (1 / c) * (c * t) = t := by field_simp [hc0.ne']
    refine Curve.crossing_inv h.2 (1 / c) b ha hb0 false 0 (c*x) (c*y) (c*z)
      le_rfl (mul_pos hc0 hx) (mul_lt_mul_of_pos_left hxy hc0) (mul_lt_mul_of_pos_left hyz hc0)
      ?_ ?_ ?_ ?_
    · change p.inv ((1 / c) * 0) - b * q.inv 0 < 0
      rw [mul_zero]
      exact hD0
    · change 0 < p.inv ((1 / c) * (c*x)) - b * q.inv (c*x)
      rwa [hcancel]
    · change p.inv ((1 / c) * (c*y)) - b * q.inv (c*y) < 0
      rwa [hcancel]
    · change 0 < p.inv ((1 / c) * (c*z)) - b * q.inv (c*z)
      rwa [hcancel]
  intro t ht
  by_contra! hbad
  let H (x : ℝ) := p.next.p.f x - q.next.p.f x
  have hH : Continuous H := p.next.continuous.sub q.next.continuous
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt H (-D x / area p.p.f) x := by
    have he : -D x / area p.p.f = -p.inv x / area p.p.f - -q.inv x / area q.p.f := by
      dsimp [D, b]
      field_simp [p.p.pos.ne', q.p.pos.ne']
      ring
    rw [he]
    exact (p.transform_deriv hx).sub (q.transform_deriv hx)
  have hH0 : H 0 = 0 := by simp [H, p.next.one, q.next.one]
  have hH1 : H 1 = 0 := by simp [H, p.next.zero, q.next.zero]
  have hHt : H t < 0 := sub_neg.mpr hbad
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun he ↦ by rw [← he, hH0] at hHt; exact lt_irrefl _ hHt)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun he ↦ by rw [he, hH1] at hHt; exact lt_irrefl _ hHt)
  obtain ⟨x, hx, hxe⟩ := exists_mvt hH hD le_rfl ht0
  obtain ⟨y, hy, hye⟩ := exists_mvt hH hD ht.1 ht1
  have hnx : -D x / area p.p.f < 0 := by
    rw [hxe, hH0, sub_zero]
    exact div_neg_of_neg_of_pos hHt (sub_pos.mpr ht0)
  have hpy : 0 < -D y / area p.p.f := by
    rw [hye, hH1]
    exact div_pos (sub_pos.mpr hHt) (sub_pos.mpr ht1)
  exact hnoswitch x y hx.1 (hx.2.trans hy.1)
    (by
      have hxa := (div_lt_iff₀ p.p.pos).mp hnx
      linarith)
    (by
      have hya := (lt_div_iff₀ p.p.pos).mp hpy
      linarith)

private theorem Curve.loss_bounds (p : Curve) {x : ℝ} (hx : 0 < x) :
    p.inv x / area p.p.f * x ≤ 1 - transform p.p.f x ∧
      1 - transform p.p.f x ≤ x / area p.p.f := by
  have h := p.transform_secant (show (0 : ℝ) ≤ 0 from le_rfl) hx
  rw [p.inv_left le_rfl, slope_def_field, transform_one_left p.p le_rfl, sub_zero] at h
  constructor
  · have hi := (div_le_iff₀ hx).mp h.2
    rw [neg_div] at hi
    linarith
  · have hi := (le_div_iff₀ hx).mp h.1
    rw [neg_div, one_div] at hi
    rw [div_eq_mul_inv, mul_comm x]
    linarith

private theorem Curve.area_of_dominated_next {p q : Curve}
    (h : ∀ x ∈ unitI, q.next.p.f x ≤ p.next.p.f x) : area q.p.f ≤ area p.p.f := by
  by_contra! hlt
  let A := area p.p.f
  let B := area q.p.f
  have h₀ : A / B < 1 := (div_lt_one q.p.pos).mpr hlt
  have hn : ∀ᶠ x in 𝓝 (0 : ℝ), A / B < p.inv x :=
    tendsto_const_nhds.eventually_lt p.inv_continuous.continuousAt.tendsto
      (by rwa [p.inv_left le_rfl])
  obtain ⟨x, hx, h₁, hi⟩ := gt_near ((eventually_lt_nhds zero_lt_one).and hn)
  have hd : 1 / B < p.inv x / A := by
    apply (lt_div_iff₀ p.p.pos).mpr
    simpa [div_eq_mul_inv, mul_comm] using hi
  have hstrict : x / B < p.inv x / A * x := by
    simpa [div_eq_mul_inv, mul_comm] using mul_lt_mul_of_pos_right hd hx
  have hp := (p.loss_bounds hx).1
  have hq := (q.loss_bounds hx).2
  have hqp : transform q.p.f x ≤ transform p.p.f x := h x ⟨hx.le, h₁.le⟩
  dsimp [A, B] at hstrict
  linarith

private theorem Curve.scaled_next {p q : Curve} (h : Dominates p.next.p.f q.next.p.f) :
    ∀ x ∈ unitI, p.next.p.f ((area p.p.f / area q.p.f) * x) ≤ q.next.p.f x := by
  let A := area p.p.f
  let B := area q.p.f
  let a₀ := A / B
  have ha₀ : 1 ≤ a₀ := (one_le_div q.p.pos).mpr (Curve.area_of_dominated_next h.1)
  intro w hw
  by_contra! hw'
  have hw0 : 0 < w := lt_of_le_of_ne hw.1 (fun he ↦ by
    rw [← he, mul_zero, p.next.one, q.next.one] at hw'
    exact (lt_irrefl _) hw')
  have hfa : Continuous fun a : ℝ ↦ p.next.p.f (a * w) :=
    p.next.continuous.comp (continuous_id.mul continuous_const)
  obtain ⟨a, ha, hpos⟩ := gt_near
    (tendsto_const_nhds.eventually_lt hfa.continuousAt.tendsto (show q.next.p.f w < _ from hw'))
  have ha1 := ha₀.trans_lt ha
  have ha' := zero_lt_one.trans ha1
  have hwa : a * w < 1 := by
    by_contra! hn
    rw [p.next.zero_right _ hn] at hpos
    exact (q.next.nonneg w).not_gt hpos
  have hinv : ∀ᶠ x in 𝓝 (0 : ℝ), a₀ / a < p.inv (a * x) := by
    have hc : Continuous (fun x : ℝ ↦ p.inv (a * x)) :=
      p.inv_continuous.comp (continuous_const.mul continuous_id)
    have ht : a₀ / a < p.inv (a * 0) := by
      rw [mul_zero, p.inv_left le_rfl]
      exact (div_lt_one ha').mpr ha
    exact tendsto_const_nhds.eventually_lt hc.continuousAt.tendsto ht
  obtain ⟨x, hx, hxw, hi⟩ := gt_near ((eventually_lt_nhds hw0).and hinv)
  have hd : 1 / B < p.inv (a * x) / A * a := by
    have h₁ := (div_lt_iff₀ ha').mp hi
    rw [div_mul_eq_mul_div]
    apply (lt_div_iff₀ p.p.pos).mpr
    simpa [a₀, div_eq_mul_inv, mul_comm] using h₁
  have hstrict : x / B < p.inv (a * x) / A * (a * x) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using mul_lt_mul_of_pos_right hd hx
  have hp := (p.loss_bounds (mul_pos ha' hx)).1
  have hq := (q.loss_bounds hx).2
  have hneg : p.next.p.f (a * x) < q.next.p.f x := by
    change transform p.p.f (a * x) < transform q.p.f x
    dsimp [A, B] at hstrict
    linarith
  have hposN : ∀ᶠ b in 𝓝 (1 : ℝ), b * q.next.p.f w < p.next.p.f (a * w) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.eventually_lt
      tendsto_const_nhds (by simpa using hpos)
  have hnegN : ∀ᶠ b in 𝓝 (1 : ℝ), p.next.p.f (a * x) < b * q.next.p.f x :=
    tendsto_const_nhds.eventually_lt
      (continuous_id.mul continuous_const).continuousAt.tendsto (by simpa using hneg)
  have hblt : ∀ᶠ b in 𝓝[<] (1 : ℝ), b < 1 := self_mem_nhdsWithin
  obtain ⟨b, hb1, hb, hbw, hbx⟩ := (hblt.and (nhdsWithin_le_nhds
    ((eventually_gt_nhds zero_lt_one).and (hposN.and hnegN)))).exists
  let z := 1 / a
  have hwz : w < z := (lt_div_iff₀ ha').mpr (by simpa [mul_comm] using hwa)
  have hz1 : z < 1 := (div_lt_one ha').mpr ha1
  have haz : a * z = 1 := by dsimp [z]; field_simp [ha'.ne']
  refine h.2 a b ha' hb true 0 x w z le_rfl hx hxw hwz ?_ (sub_neg.mpr hbx)
    (sub_pos.mpr hbw) ?_
  · change 0 < p.next.p.f (a * 0) - b * q.next.p.f 0
    simpa [p.next.one, q.next.one] using sub_pos.mpr hb1
  · change p.next.p.f (a * z) - b * q.next.p.f z < 0
    rw [haz, p.next.zero, zero_sub]
    exact neg_neg_of_pos (mul_pos hb (q.next.pos_of_lt_one hz1))

private theorem Curve.stride_next {p q : Curve} (h : Dominates p.next.p.f q.next.p.f)
    (hne : ∃ x ∈ unitI, q.next.p.f x < p.next.p.f x) :
    area p.next.p.f / area p.p.f < area q.next.p.f / area q.p.f := by
  let a := area p.p.f / area q.p.f
  have ha : 1 < a := by
    apply lt_of_le_of_ne ((one_le_div q.p.pos).mpr (Curve.area_of_dominated_next h.1))
    intro he
    obtain ⟨x, hx, hlt⟩ := hne
    have hn := Curve.scaled_next h x hx
    change p.next.p.f (a * x) ≤ _ at hn
    change 1 = a at he
    rw [← he, one_mul] at hn
    exact hlt.not_ge hn
  have ha' := zero_lt_one.trans ha
  have hs : ∀ x ∈ unitI, p.next.p.f (a * x) ≤ q.next.p.f x := Curve.scaled_next h
  let z := (1 / a + 1) / 2
  have hz0 : 0 ≤ z := div_nonneg (add_nonneg (div_nonneg zero_le_one ha'.le) zero_le_one) (by norm_num)
  have hz1 : z < 1 := by dsimp [z]; linarith [(div_lt_one ha').mpr ha]
  have haz : 1 ≤ a * z := by
    have hle : 1 / a ≤ z := by dsimp [z]; linarith [(div_lt_one ha').mpr ha]
    simpa [mul_comm] using (div_le_iff₀ ha').mp hle
  have hstrict : p.next.p.f (a * z) < q.next.p.f z := by
    rw [p.next.zero_right _ haz]
    exact q.next.pos_of_lt_one hz1
  have hh := strict_area q.next.continuous
    (p.next.continuous.comp (continuous_const.mul continuous_id))
    hs ⟨z, ⟨hz0, hz1.le⟩, hstrict⟩
  have he : area (fun x ↦ p.next.p.f (a * x)) = area p.next.p.f / a := by
    unfold area
    rw [intervalIntegral.integral_comp_mul_left _ ha'.ne', mul_zero, mul_one]
    have htail : (∫ x in 1..a, p.next.p.f x) = 0 := by
      have ht : (∫ x in 1..a, p.next.p.f x) = ∫ _ : ℝ in 1..a, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le ha.le] at ht
        exact p.next.zero_right t ht.1
      simp [ht]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (p.next.continuous.intervalIntegrable (μ := volume) 0 1)
      (p.next.continuous.intervalIntegrable (μ := volume) 1 a)
    rw [htail, add_zero] at hsplit
    rw [← hsplit]
    simp [div_eq_mul_inv, mul_comm]
  change area (fun x ↦ p.next.p.f (a * x)) < _ at hh
  rw [he] at hh
  have hh' := div_lt_div_of_pos_right hh q.p.pos
  rw [div_div, show a * area q.p.f = area p.p.f by exact div_mul_cancel₀ _ q.p.pos.ne'] at hh'
  exact hh'

private theorem linear_on {x : ℝ} (hx : x ∈ unitI) : linearProfile x = 1 - x := by
  rw [linearProfile, max_eq_left hx.1, max_eq_left (sub_nonneg.mpr hx.2)]

private theorem linear_area : area linearProfile = 1 / 2 := by
  have he : area linearProfile = ∫ x in (0 : ℝ)..1, (1 - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    exact linear_on (by simpa [unitI, uIcc_of_le zero_le_one] using hx)
  have hi : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 := continuous_id.intervalIntegrable _ _
  rw [he, intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    integral_id]
  norm_num

private noncomputable def linearCurve : Curve where
  p := by
    refine ⟨linearProfile, ?_, ?_, by rw [linear_area]; norm_num⟩
    · intro x hx y hy hxy
      rw [linear_on hx, linear_on hy]
      linarith
    · intro x hx
      rw [linear_on hx]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  continuous := (continuous_const.sub (continuous_id.max continuous_const)).max continuous_const
  one_left := fun x hx ↦ by
    change linearProfile x = 1
    norm_num [linearProfile, max_eq_right hx]
  zero_right := fun x hx ↦ by
    change linearProfile x = 0
    rw [linearProfile, max_eq_left (zero_le_one.trans hx), max_eq_right (sub_nonpos.mpr hx)]
  strict := by
    intro x hx y hy hxy
    change linearProfile y < linearProfile x
    rw [linear_on hx, linear_on hy]
    linarith

private theorem Curve.linear_dominates (g : Curve) (hg : ConvexOn ℝ (Ici 0) g.p.f) :
    Dominates linearProfile g.p.f := by
  constructor
  · intro x hx
    have h := hg.2 (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1))
      (sub_nonneg.mpr hx.2) hx.1 (sub_add_cancel 1 x)
    simpa [linear_on hx, smul_eq_mul, g.one, g.zero] using h
  · intro a b ha hb s x₀ x₁ x₂ x₃ hx₀ h₀₁ h₁₂ h₂₃ h₀ h₁ h₂ h₃
    let H (x : ℝ) := linearProfile (a * x) - b * g.p.f x
    have hno {x y z : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z)
        (hl : 0 < H x) (hm : H y < 0) (hr : 0 < H z) : False := by
      have hz := hx.trans (hxy.le.trans hyz.le)
      have heq {t : ℝ} (ht : 0 ≤ t) (hp : 0 < H t) : linearProfile (a*t) = 1-a*t := by
        have hp' : 0 < linearProfile (a*t) :=
          (mul_nonneg hb.le (g.nonneg t)).trans_lt (sub_pos.mp hp)
        have hat : a*t < 1 := by
          by_contra! hge
          have hn := linearCurve.zero_right _ hge
          change linearProfile (a*t) = 0 at hn
          linarith
        exact linear_on ⟨mul_nonneg ha.le ht, hat.le⟩
      let r := (z-y)/(z-x)
      let t := (y-x)/(z-x)
      have hd := sub_pos.mpr (hxy.trans hyz)
      have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hyz.le) hd.le
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy.le) hd.le
      have hrt : r+t=1 := by dsimp [r,t]; field_simp [hd.ne']; ring
      have hy : r*x+t*z=y := by dsimp [r,t]; field_simp [hd.ne']; ring
      have hc := hg.2 hx hz hr0 ht0 hrt
      simp only [smul_eq_mul, hy] at hc
      have hcg := mul_le_mul_of_nonneg_left hc hb.le
      have hl' : b * g.p.f x < 1-a*x := by
        dsimp [H] at hl
        rw [heq hx hl] at hl
        linarith
      have hr' : b * g.p.f z < 1-a*z := by
        dsimp [H] at hr
        rw [heq hz hr] at hr
        linarith
      have hc' : b * g.p.f y ≤ 1 - a*y := calc
        _ ≤ r*(b*g.p.f x)+t*(b*g.p.f z) := by nlinarith only [hcg]
        _ ≤ r*(1-a*x)+t*(1-a*z) := add_le_add
          (mul_le_mul_of_nonneg_left hl'.le hr0) (mul_le_mul_of_nonneg_left hr'.le ht0)
        _ = _ := by linear_combination hrt - a * hy
      have hlin : 1-a*y ≤ linearProfile (a*y) := by
        rw [linearProfile, max_eq_left (mul_nonneg ha.le (hx.trans hxy.le))]
        exact le_max_left _ _
      exact (sub_neg.mp hm).not_ge (hc'.trans hlin)
    cases s
    · exact hno (hx₀.trans h₀₁.le) h₁₂ h₂₃ h₁ h₂ h₃
    · exact hno hx₀ h₀₁ h₁₂ h₀ h₁ h₂

private theorem integral_tendsto_unit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hint : ∀ n, IntervalIntegrable (f n) volume 0 1)
    (hunit : ∀ n x, x ∈ unitI → f n x ∈ unitI)
    (hlim : ∀ x ∈ unitI, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ area (f n)) atTop (𝓝 (area g)) := by
  unfold area
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun n ↦ ?_
    rw [uIoc_of_le zero_le_one]
    exact (hint n).1.aestronglyMeasurable
  · refine Eventually.of_forall fun n ↦ ae_of_all _ fun x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    have hx' := hunit n x ⟨hx.1.le, hx.2⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg hx'.1] using hx'.2
  · exact ae_of_all _ fun x hx ↦ hlim x (by
      rw [uIoc_of_le zero_le_one] at hx
      exact ⟨hx.1.le, hx.2⟩)

private theorem Profile.area_tendsto {p : ℕ → Profile} {f : ℝ → ℝ}
    (hlim : ∀ x ∈ unitI, Tendsto (fun n ↦ (p n).f x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ area (p n).f) atTop (𝓝 (area f)) :=
  integral_tendsto_unit (fun n ↦ (p n).int unit_zero unit_one) (fun n ↦ (p n).range) hlim

private theorem Profile.next_tendsto {p : ℕ → Profile} {f : ℝ → ℝ}
    (hpos : 0 < area f) (hlim : ∀ x ∈ unitI, Tendsto (fun n ↦ (p n).f x) atTop (𝓝 (f x)))
    (x : ℝ) :
    Tendsto (fun n ↦ transform (p n).f x) atTop (𝓝 (transform f x)) := by
  have hnum : Tendsto (fun n ↦ area (excess (p n) (max x 0))) atTop
      (𝓝 (area fun t ↦ max (f t - max x 0) 0)) := by
    refine integral_tendsto_unit (fun n ↦ (p n).excess_int _ unit_zero unit_one) ?_ ?_
    · intro n t ht
      exact ⟨le_max_right _ _, max_le
        ((sub_le_self _ (le_max_right x 0)).trans ((p n).range t ht).2) zero_le_one⟩
    · intro t ht
      exact ((hlim t ht).sub tendsto_const_nhds).max tendsto_const_nhds
  exact hnum.div (Profile.area_tendsto hlim) hpos.ne'

private noncomputable def canonical : ℕ → Curve
  | 0 => linearCurve
  | n + 1 => (canonical n).next

private theorem canonical_eq (n : ℕ) : (canonical n).p.f = (transform^[n]) linearProfile := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change transform (canonical n).p.f = _
    rw [ih]

private theorem canonical_dom (n : ℕ) : Dominates (canonical n).p.f (canonical (n+1)).p.f := by
  induction n with
  | zero => exact (canonical 1).linear_dominates (transform_convex linearCurve.p)
  | succ n ih => exact Curve.dominates_next ih

private theorem canonical_anti (x : ℝ) : Antitone fun n ↦ (canonical n).p.f x := by
  apply antitone_nat_of_succ_le
  intro n
  rcases le_or_gt x 0 with hx | hx
  · simp [(canonical n).one_left x hx, (canonical (n+1)).one_left x hx]
  rcases le_or_gt 1 x with hx' | hx'
  · simp [(canonical n).zero_right x hx', (canonical (n+1)).zero_right x hx']
  exact (canonical_dom n).1 x ⟨hx.le, hx'.le⟩

private theorem canonical_area_anti : Antitone fun n ↦ area (canonical n).p.f := by
  intro k n hkn
  exact intervalIntegral.integral_mono_on zero_le_one
    ((canonical n).p.int unit_zero unit_one) ((canonical k).p.int unit_zero unit_one)
    (fun x _ ↦ canonical_anti x hkn)

private theorem canonical_area_lower (n : ℕ) : 1 / 64 ≤ area (canonical n).p.f := by
  rcases n with _ | _ | n
  · change _ ≤ area linearProfile
    rw [linear_area]
    norm_num
  · have h := transform_area_lower linearCurve.p
    change area linearProfile / 4 ≤ area (canonical 1).p.f at h
    linarith [linear_area]
  · have hA := (canonical n).p.pos
    have hAm := (canonical n).p.area_le_one
    have hB := (canonical (n+1)).p.pos
    have h := transform_area_from_slope (canonical (n+1)).p ⟨hA.le, hAm⟩
      (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      (fun x hx ↦ by rw [sub_zero]; exact transform_lower (canonical n).p hx.1)
    have hd : 0 < 64 * area (canonical (n+1)).p.f := mul_pos (by norm_num) hB
    apply le_trans ((le_div_iff₀ hd).mpr ?_) h
    ring_nf
    exact canonical_area_anti (show n ≤ 1 + n by omega)

private theorem canonical_fixed :
    ∃ h : Curve, transform h.p.f = h.p.f ∧ area h.p.f = mallows ∧
      ∀ x : ℝ, Tendsto (fun n ↦ (canonical n).p.f x) atTop (𝓝 (h.p.f x)) := by
  let F (x : ℝ) := ⨅ n, (canonical n).p.f x
  have hpt (x : ℝ) : Tendsto (fun n ↦ (canonical n).p.f x) atTop (𝓝 (F x)) :=
    tendsto_atTop_ciInf (canonical_anti x)
      ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ (canonical n).nonneg x⟩
  have harea := Profile.area_tendsto (p := fun n ↦ (canonical n).p) (fun x _ ↦ hpt x)
  have hbound : 1 / 64 ≤ area F :=
    ge_of_tendsto' harea canonical_area_lower
  have hA : 0 < area F := (by norm_num : (0 : ℝ) < 1 / 64).trans_le hbound
  let p : Profile :=
    ⟨F, (fun x hx y hy hxy ↦ le_of_tendsto_of_tendsto (hpt y) (hpt x)
      (Eventually.of_forall fun n ↦ (canonical n).p.anti hx hy hxy)),
      (fun x hx ↦ ⟨ge_of_tendsto' (hpt x) (fun n ↦ (canonical n).nonneg x),
        le_of_tendsto' (hpt x) (fun n ↦ ((canonical n).p.range x hx).2)⟩),
      hA⟩
  have hfix : transform F = F := by
    funext x
    have hT := Profile.next_tendsto (p := fun n ↦ (canonical n).p) hA (fun t _ ↦ hpt t) x
    have hU := (hpt x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique hT hU
  have hfc : Continuous F := by
    rw [← hfix]
    exact (transform_lipschitz p).continuous
  have h1 : F 0 = 1 := by
    rw [← hfix]
    exact transform_one_left p le_rfl
  let h : Curve :=
    ⟨p, hfc, (fun x hx ↦ by change F x = 1; rw [← hfix]; exact transform_one_left p hx),
      (fun x hx ↦ by change F x = 0; rw [← hfix]; exact transform_zero_right p hx),
      (by
        change StrictAntiOn F unitI
        rw [← hfix]
        exact transform_strict p hfc.continuousOn h1)⟩
  refine ⟨h, hfix, ?_, hpt⟩
  have hs := tendsto_atTop_ciInf canonical_area_anti
    ⟨0, fun _ ⟨n, hn⟩ ↦ hn ▸ (canonical n).p.pos.le⟩
  have he : mallows = ⨅ n, area (canonical n).p.f := by
    unfold mallows iInf
    simp_rw [canonical_eq]
  exact (tendsto_nhds_unique harea hs).trans he.symm

private theorem sign_eventually {u : ℕ → ℝ} {z : ℝ} {s : Bool}
    (hu : Tendsto u atTop (𝓝 z)) (hs : signAt s z) : ∀ᶠ n in atTop, signAt s (u n) := by
  cases s
  · exact hu.eventually_lt tendsto_const_nhds (show z < 0 from hs)
  · exact tendsto_const_nhds.eventually_lt hu (show 0 < z from hs)

private theorem dominates_limit {f : ℕ → ℝ → ℝ} {F g : ℝ → ℝ}
    (hlim : ∀ x : ℝ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (hdom : ∀ n, Dominates (f n) g) : Dominates F g := by
  constructor
  · intro x hx
    exact ge_of_tendsto' (hlim x) (fun n ↦ (hdom n).1 x hx)
  · intro a b ha hb s x₀ x₁ x₂ x₃ hx₀ h₀₁ h₁₂ h₂₃ h₀ h₁ h₂ h₃
    have hh (x : ℝ) (r : Bool) (hr : signAt r (F (a*x) - b*g x)) :
        ∀ᶠ n in atTop, signAt r (f n (a*x) - b*g x) :=
      sign_eventually ((hlim (a*x)).sub tendsto_const_nhds) hr
    obtain ⟨n, hn₀, hn₁, hn₂, hn₃⟩ :=
      ((hh x₀ s h₀).and ((hh x₁ (!s) h₁).and ((hh x₂ s h₂).and (hh x₃ (!s) h₃)))).exists
    exact (hdom n).2 a b ha hb s x₀ x₁ x₂ x₃ hx₀ h₀₁ h₁₂ h₂₃ hn₀ hn₁ hn₂ hn₃

private theorem area_sub_le {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) {d : ℝ}
    (h : ∀ x ∈ unitI, f x - g x ≤ d) : area f - area g ≤ d := by
  unfold area
  rw [← intervalIntegral.integral_sub hf hg]
  have hh := intervalIntegral.integral_mono_on zero_le_one (hf.sub hg)
    (intervalIntegrable_const (c := d)) h
  simpa using hh

private theorem area_abs_le {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) (hg : IntervalIntegrable g volume 0 1) {d : ℝ}
    (h : ∀ x ∈ unitI, |f x - g x| ≤ d) : |area f - area g| ≤ d := by
  rw [abs_le]
  refine ⟨?_, area_sub_le hf hg (fun t ht ↦ (abs_le.mp (h t ht)).2)⟩
  have hrev (t : ℝ) (ht : t ∈ unitI) : g t - f t ≤ d := by
    calc
      _ ≤ |g t - f t| := le_abs_self _
      _ = |f t - g t| := abs_sub_comm _ _
      _ ≤ d := h t ht
  linarith [area_sub_le hg hf hrev]

private abbrev UnitContinuous := BoundedContinuousFunction ↥unitI ℝ

private noncomputable def UnitContinuous.extend (f : UnitContinuous) (x : ℝ) : ℝ := f (clip x)

private theorem clip_eq {x : ℝ} (hx : x ∈ unitI) : clip x = ⟨x,hx⟩ :=
  Subtype.ext (by simp [clip, max_eq_left hx.1, min_eq_left hx.2])

private theorem UnitContinuous.extend_cont (f : UnitContinuous) : Continuous f.extend :=
  f.continuous.comp (((continuous_id.max continuous_const).min continuous_const).subtype_mk _)

private theorem UnitContinuous.cont_area : Continuous (fun f : UnitContinuous ↦ area f.extend) := by
  refine (LipschitzWith.mk_one ?_).continuous
  intro f g
  rw [Real.dist_eq]
  apply area_abs_le (f.extend_cont.intervalIntegrable _ _) (g.extend_cont.intervalIntegrable _ _)
  intro x hx
  simpa [UnitContinuous.extend, Real.dist_eq] using
    (BoundedContinuousFunction.dist_coe_le_dist (f := f) (g := g) (clip x))

private theorem UnitContinuous.eval_tendsto {f : ℕ → UnitContinuous} {q : UnitContinuous}
    (h : Tendsto f atTop (𝓝 q)) (x : unitI) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (q x)) :=
  (BoundedContinuousFunction.lipschitz_eval_const x).continuous.continuousAt.tendsto.comp h

local instance unitCompact : CompactSpace unitI := isCompact_iff_compactSpace.mp isCompact_Icc

private noncomputable def Profile.approx (p : Profile) : UnitContinuous :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x : unitI ↦ transform p.f x, (transform_lipschitz p).continuous.comp continuous_subtype_val⟩

@[simp] private theorem Profile.approx_apply (p : Profile) (x : unitI) :
    p.approx x = transform p.f x := rfl

private theorem Profile.approx_extend (p : Profile) : p.approx.extend = transform p.f := by
  funext x
  rcases le_or_gt x 0 with hx | hx
  · change transform p.f (clip x) = transform p.f x
    have hclip : (clip x : ℝ) = 0 := by simp [clip, max_eq_right hx]
    rw [transform_one_left p hx, hclip]
    exact transform_one_left p le_rfl
  rcases le_or_gt 1 x with hx' | hx'
  · change transform p.f (clip x) = transform p.f x
    have hclip : (clip x : ℝ) = 1 := by simp [clip, max_eq_left hx.le, min_eq_right hx']
    rw [transform_zero_right p hx', hclip]
    exact transform_zero_right p le_rfl
  rw [UnitContinuous.extend, clip_eq ⟨hx.le, hx'.le⟩]
  rfl

private theorem Profile.approx_compact (p : ℕ → Profile) {δ : ℝ} (hδ : 0 < δ)
    (hlo : ∀ n, δ ≤ area (p n).f) : IsCompact (closure (Set.range fun n ↦ (p n).approx)) := by
  let K : NNReal := ⟨δ⁻¹, inv_nonneg.mpr hδ.le⟩
  refine BoundedContinuousFunction.arzela_ascoli unitI isCompact_Icc (Set.range fun n ↦ (p n).approx) ?_ ?_
  · rintro q x ⟨n, rfl⟩
    exact transform_range (p n) x
  · apply (LipschitzWith.uniformEquicontinuous _ K ?_).equicontinuous
    rintro ⟨q, n, rfl⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (transform (p n).f x) (transform (p n).f y) ≤ δ⁻¹ * dist (x : ℝ) (y : ℝ)
    have hh := (transform_lipschitz (p n)).dist_le_mul (x : ℝ) (y : ℝ)
    exact hh.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hδ (hlo n)) dist_nonneg)

private theorem pointwise_of_approx {p : ℕ → Profile} {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ n x, x ∈ unitI → |(p (n+1)).f x - transform (p n).f x| ≤ e n)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {q : UnitContinuous}
    (hq : Tendsto (fun n ↦ (p (u n)).approx) atTop (𝓝 q)) :
    ∀ x ∈ unitI, Tendsto (fun n ↦ (p (u n + 1)).f x) atTop (𝓝 (q.extend x)) := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro d hd
  have ha := UnitContinuous.eval_tendsto hq ⟨x,hx⟩
  have ha' : ∀ᶠ n in atTop, dist (transform (p (u n)).f x) (q.extend x) < d / 2 := by
    rw [UnitContinuous.extend, clip_eq hx]
    exact Metric.tendsto_nhds.mp ha _ (half_pos hd)
  have hb' : ∀ᶠ n in atTop, e (u n) < d / 2 :=
    (he.comp hu).eventually_lt tendsto_const_nhds (half_pos hd)
  filter_upwards [ha', hb'] with n hn₁ hn₂
  have hn₃ : dist ((p (u n + 1)).f x) (transform (p (u n)).f x) ≤ e (u n) := by
    rw [Real.dist_eq]
    exact herr (u n) x hx
  linarith [dist_triangle ((p (u n + 1)).f x) (transform (p (u n)).f x) (q.extend x)]

private theorem omega_area {Ω : Set UnitContinuous} (hco : IsCompact Ω) (hno : Ω.Nonempty)
    (curve : ∀ q ∈ Ω, Curve) (hcurve : ∀ q hq, (curve q hq).p.f = q.extend)
    (hprev : ∀ q ∈ Ω, ∃ r ∈ Ω, q.extend = transform r.extend) :
    ∀ q ∈ Ω, area q.extend = mallows := by
  obtain ⟨h, hfix, harea, htend⟩ := canonical_fixed
  have hstep (q : UnitContinuous) (hq : q ∈ Ω) (r : UnitContinuous) (hr : r ∈ Ω)
      (he : q.extend = transform r.extend) : (curve q hq).p.f = (curve r hr).next.p.f := by
    rw [hcurve]
    change q.extend = transform (curve r hr).p.f
    rw [hcurve]
    exact he
  have hdom_n (n : ℕ) : ∀ q ∈ Ω, Dominates (canonical n).p.f q.extend := by
    induction n with
    | zero =>
      intro q hq
      obtain ⟨r, hr, he⟩ := hprev q hq
      rw [← hcurve q hq]
      apply (curve q hq).linear_dominates
      rw [hstep q hq r hr he]
      exact transform_convex (curve r hr).p
    | succ n ih =>
      intro q hq
      obtain ⟨r, hr, he⟩ := hprev q hq
      have hp := ih r hr
      rw [← hcurve r hr] at hp
      rw [← hcurve q hq, hstep q hq r hr he]
      exact Curve.dominates_next hp
  have hdom (q : UnitContinuous) (hq : q ∈ Ω) : Dominates h.p.f q.extend :=
    dominates_limit htend (fun n ↦ hdom_n n q hq)
  have hle (q : UnitContinuous) (hq : q ∈ Ω) : area q.extend ≤ area h.p.f := by
    exact intervalIntegral.integral_mono_on zero_le_one (q.extend_cont.intervalIntegrable _ _)
      (h.p.int unit_zero unit_one) (fun x hx ↦ (hdom q hq).1 x hx)
  obtain ⟨m, hm, hmin⟩ := hco.exists_isMinOn hno UnitContinuous.cont_area.continuousOn
  have hge : area h.p.f ≤ area m.extend := by
    by_contra! hn
    have hex : ∃ x ∈ unitI, m.extend x < h.p.f x := by
      by_contra! hall
      have hA := intervalIntegral.integral_mono_on zero_le_one (h.p.int unit_zero unit_one)
        (m.extend_cont.intervalIntegrable _ _) hall
      exact hn.not_ge hA
    obtain ⟨r, hr, he⟩ := hprev m hm
    have hd := hdom m hm
    rw [he, ← hcurve r hr] at hd hex
    change Dominates h.p.f (curve r hr).next.p.f at hd
    have hf' : h.next.p.f = h.p.f := hfix
    rw [← hf'] at hd hex
    have hs := Curve.stride_next hd hex
    rw [hf', div_self h.p.pos.ne'] at hs
    change 1 < area (transform (curve r hr).p.f) / area (curve r hr).p.f at hs
    rw [hcurve r hr, ← he] at hs
    have hrp : 0 < area r.extend := by rw [← hcurve r hr]; exact (curve r hr).p.pos
    exact ((one_lt_div hrp).mp hs).not_ge (show area m.extend ≤ area r.extend from hmin hr)
  intro q hq
  rw [← harea]
  exact (hle q hq).antisymm (hge.trans (hmin hq))

private theorem UnitContinuous.extend_left (q : UnitContinuous) {x : ℝ} (hx : x ≤ 0) :
    q.extend x = q.extend 0 := by
  have he : clip x = clip 0 := Subtype.ext (by simp [clip, max_eq_right hx])
  simp [UnitContinuous.extend, he]

private theorem UnitContinuous.extend_right (q : UnitContinuous) {x : ℝ} (hx : 1 ≤ x) :
    q.extend x = q.extend 1 := by
  have he : clip x = clip 1 := Subtype.ext (by
    simp [clip, max_eq_left (zero_le_one.trans hx), min_eq_right hx])
  simp [UnitContinuous.extend, he]

private theorem Profile.tendsto_mallows {p : ℕ → Profile} {e : ℕ → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hlo : ∀ n, δ ≤ area (p n).f) (hε : Tendsto e atTop (𝓝 0))
    (herr : ∀ n x, x ∈ unitI → |(p (n+1)).f x - transform (p n).f x| ≤ e n) :
    Tendsto (fun n ↦ area (p n).f) atTop (𝓝 mallows) := by
  let v (n : ℕ) := (p n).approx
  let K := closure (Set.range v)
  let Ω : Set UnitContinuous := {q | MapClusterPt q atTop v}
  have hK : IsCompact K := Profile.approx_compact p hδ hlo
  have hvK (n : ℕ) : v n ∈ K := subset_closure (mem_range_self n)
  have hC : IsCompact Ω := hK.of_isClosed_subset isClosed_setOfPred_clusterPt (fun q hq ↦
    isClosed_closure.mem_of_mapClusterPt hq (Eventually.of_forall hvK))
  have hN : Ω.Nonempty := by
    obtain ⟨q, _, a, ha, hq⟩ := hK.tendsto_subseq hvK
    exact ⟨q, MapClusterPt.of_comp ha.tendsto_atTop hq.mapClusterPt⟩
  have hBasics (q : UnitContinuous) (hq : q ∈ Ω) :
      AntitoneOn q.extend unitI ∧ (∀ x ∈ unitI, q.extend x ∈ unitI) ∧
        δ / 4 ≤ area q.extend ∧ q.extend 0 = 1 ∧ q.extend 1 = 0 := by
    obtain ⟨a, ha, ht⟩ := MapClusterPt.tendsto_subseq hq
    have hp (x : ℝ) : Tendsto (fun n ↦ transform (p (a n)).f (clip x)) atTop (𝓝 (q.extend x)) :=
      UnitContinuous.eval_tendsto ht (clip x)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy hxy
      apply le_of_tendsto_of_tendsto' (hp y) (hp x)
      rw [clip_eq hx, clip_eq hy]
      exact fun n ↦ transform_anti (p (a n)) hxy
    · intro x hx
      exact ⟨ge_of_tendsto' (hp x) (fun n ↦ (transform_range (p (a n)) _).1),
        le_of_tendsto' (hp x) (fun n ↦ (transform_range (p (a n)) _).2)⟩
    · refine ge_of_tendsto' (UnitContinuous.cont_area.continuousAt.tendsto.comp ht) fun n ↦ ?_
      change δ / 4 ≤ area (p (a n)).approx.extend
      rw [Profile.approx_extend]
      exact (div_le_div_of_nonneg_right (hlo _) (by norm_num)).trans (transform_area_lower _)
    · have he : (clip 0 : ℝ) = 0 := by simp [clip]
      have ht' := hp 0
      simp_rw [he, transform_one_left _ le_rfl] at ht'
      exact tendsto_nhds_unique ht' tendsto_const_nhds
    · have he : (clip 1 : ℝ) = 1 := by simp [clip]
      have ht' := hp 1
      simp_rw [he, transform_zero_right _ le_rfl] at ht'
      exact tendsto_nhds_unique ht' tendsto_const_nhds
  let prof (q : UnitContinuous) (hq : q ∈ Ω) : Profile :=
    ⟨q.extend, (hBasics q hq).1, (hBasics q hq).2.1,
      (div_pos hδ (by norm_num)).trans_le (hBasics q hq).2.2.1⟩
  have hPrev (q : UnitContinuous) (hq : q ∈ Ω) : ∃ r ∈ Ω, q.extend = transform r.extend := by
    obtain ⟨a, ha, hat⟩ := MapClusterPt.tendsto_subseq hq
    let b (n : ℕ) := a (n+1) - 1
    have hIdx (n : ℕ) : b n + 1 = a (n+1) := by
      have hn := ha (show 0 < n+1 by omega)
      dsimp [b]
      omega
    have hb : StrictMono b := by
      intro n m hnm
      have hlt := ha (Nat.add_lt_add_right hnm 1)
      have h₁ := hIdx n
      have h₂ := hIdx m
      omega
    obtain ⟨r, _, c, hc, hct⟩ := hK.tendsto_subseq (fun n ↦ hvK (b n))
    have hbc := hb.tendsto_atTop.comp hc.tendsto_atTop
    have hr : r ∈ Ω := MapClusterPt.of_comp hbc hct.mapClusterPt
    refine ⟨r, hr, funext fun x ↦ ?_⟩
    have hpt := pointwise_of_approx hε herr hbc hct
    have hT := Profile.next_tendsto (p := fun n ↦ p (b (c n) + 1)) (prof r hr).pos hpt x
    rcases le_or_gt x 0 with hx | hx
    · rw [q.extend_left hx, (hBasics q hq).2.2.2.1]
      exact (transform_one_left (prof r hr) hx).symm
    rcases le_or_gt 1 x with hx' | hx'
    · rw [q.extend_right hx', (hBasics q hq).2.2.2.2]
      exact (transform_zero_right (prof r hr) hx').symm
    have hxI : x ∈ unitI := ⟨hx.le, hx'.le⟩
    have hqu : Tendsto (fun n ↦ transform (p (b (c n)+1)).f x) atTop (𝓝 (q.extend x)) := by
      have ht := hat.comp ((tendsto_add_atTop_nat 1).comp hc.tendsto_atTop)
      have ht' := UnitContinuous.eval_tendsto ht ⟨x, hxI⟩
      simpa [v, Function.comp_def, hIdx, UnitContinuous.extend, clip_eq hxI] using ht'
    exact tendsto_nhds_unique hqu hT
  let curve (q : UnitContinuous) (hq : q ∈ Ω) : Curve := by
    refine ⟨prof q hq, q.extend_cont, ?_, ?_, ?_⟩
    · intro x hx
      exact (q.extend_left hx).trans (hBasics q hq).2.2.2.1
    · intro x hx
      exact (q.extend_right hx).trans (hBasics q hq).2.2.2.2
    · obtain ⟨r, hr, he⟩ := hPrev q hq
      change StrictAntiOn q.extend unitI
      rw [he]
      exact transform_strict (prof r hr) r.extend_cont.continuousOn (hBasics r hr).2.2.2.1
  have hOmega := omega_area hC hN curve (fun _ _ ↦ rfl) hPrev
  let A (q : UnitContinuous) := area q.extend
  have hAcont : Continuous A := UnitContinuous.cont_area
  have ht : Tendsto (fun n ↦ A (v n)) atTop (𝓝 mallows) := by
    apply (hK.image hAcont).tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n ↦ ⟨v n, hvK n, rfl⟩)
    intro x _ hx
    obtain ⟨a, ha, hta⟩ := hx.tendsto_subseq
    obtain ⟨q, _, b, hb, htb⟩ := hK.tendsto_subseq (fun n ↦ hvK (a n))
    have hq : q ∈ Ω := MapClusterPt.of_comp (ha.tendsto_atTop.comp hb.tendsto_atTop) htb.mapClusterPt
    exact (tendsto_nhds_unique (hta.comp hb.tendsto_atTop) (hAcont.continuousAt.tendsto.comp htb))
      |>.trans (hOmega q hq)
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply Metric.tendsto_nhds.mpr
  intro d hd
  have h₁ := Metric.tendsto_nhds.mp ht (d / 2) (half_pos hd)
  have h₂ := hε.eventually_lt tendsto_const_nhds (half_pos hd)
  filter_upwards [h₁,h₂] with n hn₁ hn₂
  have h₃ : dist (area (p (n+1)).f) (A (v n)) ≤ e n := by
    rw [Real.dist_eq]
    apply area_abs_le ((p (n+1)).int unit_zero unit_one)
      ((v n).extend_cont.intervalIntegrable _ _)
    simpa [A, v, Profile.approx_extend] using herr n
  linarith [dist_triangle (area (p (n+1)).f) (A (v n)) mallows]

private def positiveLetters (l : List ℕ) : List ℕ := l.filter (fun a ↦ decide (0 < a))

private theorem mem_positiveLetters {a : ℕ} {l : List ℕ} :
    a ∈ positiveLetters l ↔ a ∈ l ∧ 0 < a := by simp [positiveLetters]

private theorem deploy_length (i : ℕ) (l : List ℕ) : (deploy i l).length = l.sum := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => simp [deploy, ih, List.sum_cons]

private theorem deploy_append (i : ℕ) (l r : List ℕ) :
    deploy i (l ++ r) = deploy i l ++ deploy (i + l.length) r := by
  induction l generalizing i with
  | nil => simp [deploy]
  | cons a l ih =>
    simp only [List.cons_append, deploy, ih, List.length_cons, List.append_assoc]
    rw [Nat.add_right_comm i 1 l.length, Nat.add_assoc]

private theorem deploy_zero (i : ℕ) {l : List ℕ} (h : ∀ a ∈ l, a = 0) : deploy i l = [] := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    rw [deploy, h a (List.mem_cons_self), List.replicate_zero, List.nil_append]
    exact ih _ (fun a ha ↦ h a (List.mem_cons_of_mem _ ha))

private theorem deploy_range {a i : ℕ} {l : List ℕ} (h : a ∈ deploy i l) :
    i ≤ a ∧ a < i + l.length := by
  induction l generalizing i with
  | nil => exact (List.not_mem_nil h).elim
  | cons m l ih =>
    rw [deploy, List.mem_append] at h
    rcases h with h | h
    · have h' := List.eq_of_mem_replicate h
      simp [h']
    · have h' := ih h
      simp only [List.length_cons]
      omega

private theorem deploy_sorted (i : ℕ) (l : List ℕ) : (deploy i l).Pairwise (· ≤ ·) := by
  induction l generalizing i with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [deploy, List.pairwise_append]
    refine ⟨?_, ih _, ?_⟩
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · intro x hx y hy
      rw [List.eq_of_mem_replicate hx]
      exact (Nat.le_succ _).trans (deploy_range hy).1

private theorem deploy_has {i j : ℕ} {l : List ℕ} (h : ∀ a ∈ l, 0 < a)
    (hij : i ≤ j) (hj : j < i + l.length) : j ∈ deploy i l := by
  induction l generalizing i with
  | nil => simp at hj; omega
  | cons a l ih =>
    rw [deploy, List.mem_append]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact Or.inl (List.mem_replicate.mpr ⟨(h a List.mem_cons_self).ne', rfl⟩)
    · refine Or.inr (ih (fun a ha ↦ h a (List.mem_cons_of_mem _ ha)) hlt ?_)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hj

private theorem positive_decompose {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    ∃ z, l = positiveLetters l ++ z ∧ ∀ a ∈ z, a = 0 := by
  induction l with
  | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    by_cases ha : 0 < a
    · obtain ⟨z, hz, h0⟩ := ih h.2
      refine ⟨z, ?_, h0⟩
      simpa [positiveLetters, ha] using congrArg (a :: ·) hz
    · have hz (b : ℕ) (hb : b ∈ a :: l) : b = 0 := by
        have ha' : a = 0 := by omega
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha'
        · have hba := h.1 b hb
          omega
      have he : positiveLetters (a :: l) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro b hb
        obtain ⟨hb, hbp⟩ := mem_positiveLetters.mp hb
        have := hz b hb
        omega
      exact ⟨a :: l, by simp [he], hz⟩

private theorem positive_sorted {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    (positiveLetters l).Pairwise (· ≥ ·) :=
  List.Pairwise.filter _ h

private def Word.offset (w : Word) : ℕ := if w.negExp then 0 else 1

private theorem Word.offset_le (w : Word) : w.offset ≤ 1 := by
  unfold Word.offset
  split <;> omega

private theorem Word.step_sorted (w : Word) : w.step.letters.Pairwise (· ≥ ·) :=
  (deploy_sorted w.offset w.letters).reverse

private theorem Word.positive_step (w : Word) (h : w.letters.Pairwise (· ≥ ·)) :
    positiveLetters w.step.letters = (positiveLetters (deploy w.offset (positiveLetters w.letters))).reverse := by
  have hd : deploy w.offset w.letters = deploy w.offset (positiveLetters w.letters) := by
    obtain ⟨z, hz, h0⟩ := positive_decompose h
    conv_lhs => rw [hz]
    rw [deploy_append, deploy_zero _ h0, List.append_nil]
  change positiveLetters (deploy w.offset w.letters).reverse = _
  rw [hd]
  exact List.filter_reverse

private theorem positive_deploy_of_pos (i : ℕ) (hi : 0 < i) (l : List ℕ) :
    positiveLetters (deploy i l) = deploy i l := by
  apply List.filter_eq_self.mpr
  intro a ha
  exact decide_eq_true (hi.trans_le (deploy_range ha).1)

private theorem positive_deploy_zero (a : ℕ) (l : List ℕ) :
    positiveLetters (deploy 0 (a :: l)) = deploy 1 l := by
  change ((List.replicate a 0 ++ deploy 1 l).filter (fun a ↦ decide (0 < a))) = _
  have hz : (List.replicate a (0 : ℕ)).filter (fun a ↦ decide (0 < a)) = [] := by
    induction a with
    | zero => rfl
    | succ a ih => simp [List.replicate_succ, ih]
  rw [List.filter_append, hz, List.nil_append]
  exact positive_deploy_of_pos 1 zero_lt_one l

private theorem sum_poslist {l : List ℕ} (h : ∀ a ∈ l, 0 < a) : l.length ≤ l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem sum_poslist_of_mem {l : List ℕ} {a : ℕ} (ha : a ∈ l) (h : ∀ b ∈ l, 0 < b) :
    a + l.length ≤ l.sum + 1 := by
  induction l with
  | nil => exact (List.not_mem_nil ha).elim
  | cons b l ih =>
    have hb := h b List.mem_cons_self
    have hl (x : ℕ) (hx : x ∈ l) := h x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.mp ha with rfl | ha
    · have hh := sum_poslist hl
      simp only [List.length_cons, List.sum_cons]
      omega
    · have hh := ih ha hl
      simp only [List.length_cons, List.sum_cons]
      omega

private theorem head_bound {l : List ℕ} (h : l.Pairwise (· ≥ ·)) {a : ℕ} (ha : a ∈ l) :
    a ≤ l.headD 0 := by
  rcases l with _ | ⟨b,l⟩
  · exact (List.not_mem_nil ha).elim
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact (List.pairwise_cons.mp h).1 a ha

private theorem head_of_bound {l : List ℕ} (h : l.Pairwise (· ≥ ·)) {a : ℕ}
    (ha : a ∈ l) (hb : ∀ b ∈ l, b ≤ a) : l.headD 0 = a := by
  apply le_antisymm _ (head_bound h ha)
  rcases l with _ | ⟨b,l⟩
  · exact (List.not_mem_nil ha).elim
  · exact hb b List.mem_cons_self

private noncomputable def underLetter (M a : ℕ) (x : ℝ) : ℝ :=
  if x ≤ (a : ℝ) / (M : ℝ) then 1 else 0

private noncomputable def survival (M : ℕ) (l : List ℕ) (x : ℝ) : ℝ :=
  (l.map (fun a ↦ underLetter M a x)).sum

private theorem underLetter_anti (M a : ℕ) : Antitone (underLetter M a) := by
  intro x y hxy
  by_cases hy : y ≤ (a : ℝ) / (M : ℝ)
  · simp [underLetter, hy, hxy.trans hy]
  · by_cases hx : x ≤ (a : ℝ) / (M : ℝ) <;> simp [underLetter, hx, hy]

private theorem underLetter_bounds (M a : ℕ) (x : ℝ) : 0 ≤ underLetter M a x ∧ underLetter M a x ≤ 1 := by
  unfold underLetter
  split <;> norm_num

private theorem survival_anti (M : ℕ) (l : List ℕ) : Antitone (survival M l) := by
  induction l with
  | nil => exact fun _ _ _ ↦ le_rfl
  | cons a l ih =>
    intro x y hxy
    exact add_le_add (underLetter_anti M a hxy) (ih hxy)

private theorem survival_bounds (M : ℕ) (l : List ℕ) (x : ℝ) :
    0 ≤ survival M l x ∧ survival M l x ≤ l.length := by
  induction l with
  | nil => simp [survival]
  | cons a l ih =>
    simpa [survival, List.sum_cons, add_comm] using
      And.intro (add_nonneg (underLetter_bounds M a x).1 ih.1)
        (add_le_add (underLetter_bounds M a x).2 ih.2)

private theorem survival_of_failed {M : ℕ} {x : ℝ} {l : List ℕ}
    (h : ∀ a ∈ l, (a : ℝ) / (M : ℝ) < x) : survival M l x = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change underLetter M a x + survival M l x = _
    rw [ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb))]
    simp [underLetter, (h a List.mem_cons_self).not_ge]

private theorem survival_at_zero (M : ℕ) (l : List ℕ) : survival M l 0 = l.length := by
  induction l with
  | nil => simp [survival]
  | cons a l ih =>
    have h : 0 ≤ (a : ℝ) / (M : ℝ) := by positivity
    change underLetter M a 0 + survival M l 0 = _
    simp [underLetter, h, ih, add_comm]

private theorem survival_append (M : ℕ) (l r : List ℕ) (x : ℝ) :
    survival M (l ++ r) x = survival M l x + survival M r x := by
  simp [survival]

private theorem survival_reverse (M : ℕ) (l : List ℕ) (x : ℝ) :
    survival M l.reverse x = survival M l x := by simp [survival]

private theorem survival_filter_pos {M : ℕ} {x : ℝ} (hx : 0 < x) (l : List ℕ) :
    survival M (positiveLetters l) x = survival M l x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : 0 < a
    · simpa only [positiveLetters, List.filter_cons, decide_eq_true ha, if_true, survival,
        List.map_cons, List.sum_cons] using congrArg (underLetter M a x + ·) ih
    · have he : a = 0 := by omega
      subst a
      change survival M ((0 :: l).filter (fun a ↦ decide (0 < a))) x =
        underLetter M 0 x + survival M l x
      simpa [positiveLetters, underLetter, hx.not_ge] using ih

private theorem survival_drop {M : ℕ} {l : List ℕ} (h : l.Pairwise (· ≥ ·)) (x : ℝ) (k : ℕ) :
    max (survival M l x - (k : ℝ)) 0 = survival M (l.drop k) x := by
  induction k generalizing l with
  | zero => simpa using max_eq_left (survival_bounds M l x).1
  | succ k ih =>
    rcases l with _ | ⟨a,l⟩
    · change max (0 - (k.succ : ℝ)) 0 = 0
      exact max_eq_right (sub_nonpos.mpr (Nat.cast_nonneg k.succ))
    rw [List.pairwise_cons] at h
    by_cases ha : x ≤ (a : ℝ) / (M : ℝ)
    · change max (underLetter M a x + survival M l x - (k.succ : ℝ)) 0 = survival M (l.drop k) x
      simp only [underLetter, if_pos ha, Nat.cast_succ]
      rw [show 1 + survival M l x - ((k : ℝ) + 1) = survival M l x - (k : ℝ) by ring]
      exact ih h.2
    · have he : survival M (a :: l) x = 0 := by
        apply survival_of_failed
        intro b hb
        have hb' : b ≤ a := (List.mem_cons.mp hb).elim (· ▸ le_rfl) (h.1 b)
        have hh := div_le_div_of_nonneg_right (show (b : ℝ) ≤ (a : ℝ) by exact_mod_cast hb')
          (by positivity : (0 : ℝ) ≤ (M : ℝ))
        exact hh.trans_lt (lt_of_not_ge ha)
      have htail : survival M (l.drop k) x = 0 := by
        apply survival_of_failed
        intro b hb
        have hb' := h.1 b (List.mem_of_mem_drop hb)
        have hh := div_le_div_of_nonneg_right (show (b : ℝ) ≤ (a : ℝ) by exact_mod_cast hb')
          (by positivity : (0 : ℝ) ≤ (M : ℝ))
        exact hh.trans_lt (lt_of_not_ge ha)
      change max (survival M (a :: l) x - (k.succ : ℝ)) 0 = survival M (l.drop k) x
      rw [he, htail, max_eq_right (sub_nonpos.mpr (Nat.cast_nonneg k.succ))]

private theorem area_underLetter {M a : ℕ} (hle : a ≤ M) (hM : 0 < M) :
    area (underLetter M a) = (a : ℝ) / (M : ℝ) := by
  let y : ℝ := (a : ℝ) / (M : ℝ)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one (by exact_mod_cast hM)).mpr (by exact_mod_cast hle)
  have hF : underLetter M a = (Iic y).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
    funext x
    simp only [underLetter, indicator, mem_Iic, y]
  have hI : Ioc (0 : ℝ) 1 ∩ Iic y = Ioc 0 y := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Iic]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.trans hy1⟩, h.2⟩⟩
  rw [area, hF, intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic,
    hI, setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hy0,
    smul_eq_mul, mul_one]

private theorem area_survival {M : ℕ} {l : List ℕ} (hM : 0 < M) (hle : ∀ a ∈ l, a ≤ M) :
    area (survival M l) = (l.sum : ℝ) / (M : ℝ) := by
  induction l with
  | nil => simp [area, survival]
  | cons a l ih =>
    have ha := anti_integrable ((underLetter_anti M a).antitoneOn unitI) unit_zero unit_one
    have hl := anti_integrable ((survival_anti M l).antitoneOn unitI) unit_zero unit_one
    change (∫ x in 0..1, underLetter M a x + survival M l x) = _
    rw [intervalIntegral.integral_add ha hl]
    change area (underLetter M a) + area (survival M l) = _
    rw [area_underLetter (hle a List.mem_cons_self) hM, ih (fun b hb ↦ hle b (List.mem_cons_of_mem _ hb))]
    simp [List.sum_cons, add_div]

private structure RowData where
  entries : List ℕ
  ordered : entries.Pairwise (· ≥ ·)
  positive : ∀ a ∈ entries, 0 < a
  nonempty : entries ≠ []

private def RowData.count (r : RowData) : ℕ := r.entries.length

private def RowData.top (r : RowData) : ℕ := r.entries.headD 0

private def RowData.mass (r : RowData) : ℕ := r.entries.sum

private theorem RowData.count_pos (r : RowData) : 0 < r.count :=
  List.length_pos_iff.mpr r.nonempty

private theorem RowData.top_mem (r : RowData) : r.top ∈ r.entries := by
  rcases r with ⟨l, ho, hp, hn⟩
  cases l with
  | nil => exact (hn rfl).elim
  | cons a l => exact List.mem_cons_self

private theorem RowData.top_pos (r : RowData) : 0 < r.top := r.positive _ r.top_mem

private theorem RowData.count_le_mass (r : RowData) : r.count ≤ r.mass := sum_poslist r.positive

private theorem RowData.mass_pos (r : RowData) : 0 < r.mass :=
  r.count_pos.trans_le r.count_le_mass

private theorem RowData.entry_le_top (r : RowData) {a : ℕ} (ha : a ∈ r.entries) : a ≤ r.top :=
  head_bound r.ordered ha

private theorem sum_bound {l : List ℕ} {b : ℕ} (h : ∀ a ∈ l, a ≤ b) : l.sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h₁ := h a List.mem_cons_self
    have h₂ := ih (fun x hx ↦ h x (List.mem_cons_of_mem _ hx))
    simpa [List.length_cons, List.sum_cons, Nat.add_mul, add_comm] using Nat.add_le_add h₁ h₂

private theorem RowData.mass_le (r : RowData) : r.mass ≤ r.count * r.top :=
  sum_bound (fun _ ↦ r.entry_le_top)

private theorem RowData.top_le_mass (r : RowData) : r.top ≤ r.mass :=
  List.le_sum_of_mem r.top_mem

private noncomputable def RowData.shape (r : RowData) (x : ℝ) : ℝ :=
  survival r.top r.entries x / (r.count : ℝ)

private theorem RowData.shape_anti (r : RowData) : Antitone r.shape := by
  intro x y hxy
  exact div_le_div_of_nonneg_right (survival_anti r.top r.entries hxy) (by positivity)

private theorem RowData.shape_area (r : RowData) :
    area r.shape = (r.mass : ℝ) / ((r.count : ℝ) * (r.top : ℝ)) := by
  unfold area RowData.shape
  rw [intervalIntegral.integral_div]
  change area (survival r.top r.entries) / (r.count : ℝ) = _
  rw [area_survival r.top_pos (fun _ ↦ r.entry_le_top), div_div, mul_comm]
  rfl

private noncomputable def RowData.profile (r : RowData) : Profile where
  f := r.shape
  anti := r.shape_anti.antitoneOn unitI
  range := by
    intro x hx
    have h := survival_bounds r.top r.entries x
    exact ⟨div_nonneg h.1 (by positivity), (div_le_one (by exact_mod_cast r.count_pos)).mpr h.2⟩
  pos := by
    rw [r.shape_area]
    exact div_pos (by exact_mod_cast r.mass_pos)
      (mul_pos (by exact_mod_cast r.count_pos) (by exact_mod_cast r.top_pos))

private theorem RowData.shape_zero (r : RowData) : r.shape 0 = 1 := by
  rw [RowData.shape, survival_at_zero]
  change (r.count : ℝ) / r.count = 1
  exact div_self (by exact_mod_cast r.count_pos.ne')

private theorem RowData.grid_value (r : RowData) (k : ℕ) :
    transform r.shape ((k : ℝ) / (r.count : ℝ)) = ((r.entries.drop k).sum : ℝ) / (r.mass : ℝ) := by
  let P : ℝ := r.count
  have hP : 0 < P := by dsimp [P]; exact_mod_cast r.count_pos
  change transform r.profile.f ((k : ℝ) / P) = _
  rw [transform_eq r.profile (div_nonneg (by positivity : (0 : ℝ) ≤ k) hP.le)]
  have he (t : ℝ) : excess r.profile ((k : ℝ) / P) t = survival r.top (r.entries.drop k) t / P := by
    change max (survival r.top r.entries t / P - (k : ℝ) / P) 0 = _
    rw [← sub_div, ← zero_div P, max_div_div_right hP.le, survival_drop r.ordered]
  simp_rw [he, intervalIntegral.integral_div]
  change (area (survival r.top (r.entries.drop k)) / P) / area r.shape = _
  rw [area_survival r.top_pos (fun a ha ↦ r.entry_le_top (List.mem_of_mem_drop ha)), r.shape_area]
  have hM : (r.top : ℝ) ≠ 0 := by exact_mod_cast r.top_pos.ne'
  have hS : (r.mass : ℝ) ≠ 0 := by exact_mod_cast r.mass_pos.ne'
  field_simp [show P ≠ 0 from hP.ne', hM, hS]
  rfl

private def RowData.rawNext (r : RowData) (c : ℕ) : List ℕ :=
  (positiveLetters (deploy c r.entries)).reverse

private theorem RowData.next_top (r : RowData) {q : RowData} {c : ℕ}
    (hrq : q.entries = r.rawNext c) : q.top = r.count - 1 + c := by
  have hmem (a : ℕ) : a ∈ q.entries ↔ a ∈ deploy c r.entries ∧ 0 < a := by
    rw [hrq, RowData.rawNext, List.mem_reverse, mem_positiveLetters]
  have hbound (a : ℕ) (ha : a ∈ q.entries) : a ≤ r.count - 1 + c := by
    have hb := (deploy_range ((hmem a).mp ha).1).2
    change a < c + r.count at hb
    have hc := r.count_pos
    omega
  have hpos := q.top_pos.trans_le (hbound _ q.top_mem)
  apply head_of_bound q.ordered _ hbound
  exact (hmem _).mpr ⟨deploy_has r.positive (by omega) (by
    change r.count - 1 + c < c + r.count
    have hh := r.count_pos
    omega), hpos⟩

private theorem RowData.next_count (r : RowData) {q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) : q.count = r.mass - (1 - c) * r.top := by
  change q.entries.length = _
  rw [hrq, RowData.rawNext, List.length_reverse]
  rcases c with _ | c
  · have hn := r.nonempty
    cases hl : r.entries with
    | nil => exact (hn hl).elim
    | cons a l =>
      rw [positive_deploy_zero, deploy_length]
      simp [RowData.mass, RowData.top, hl]
  · have h0 : c = 0 := by omega
    subst c
    rw [positive_deploy_of_pos 1 zero_lt_one, deploy_length]
    simp [RowData.mass]

private theorem RowData.support_of_next (r : RowData) {q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) {a : ℕ} (ha : 0 < a) (ha' : a ≤ q.top) : a ∈ q.entries := by
  rw [hrq, RowData.rawNext, List.mem_reverse, mem_positiveLetters]
  refine ⟨deploy_has r.positive (by omega) ?_, ha⟩
  rw [r.next_top hrq] at ha'
  change a < c + r.count
  have hh := r.count_pos
  omega

private theorem underLetter_ceil {M : ℕ} (hM : 0 < M) (a : ℕ) (x : ℝ) :
    underLetter M a x = if ⌈x * (M : ℝ)⌉₊ ≤ a then 1 else 0 := by
  unfold underLetter
  simp only [Nat.ceil_le, le_div_iff₀ (by exact_mod_cast hM : 0 < (M : ℝ))]

private theorem survival_deploy {M : ℕ} (hM : 0 < M) (l : List ℕ) (c : ℕ) (x : ℝ) :
    survival M (deploy c l) x = ((l.drop (⌈x * (M : ℝ)⌉₊ - c)).sum : ℝ) := by
  let d := ⌈x * (M : ℝ)⌉₊
  change survival M (deploy c l) x = ((l.drop (d - c)).sum : ℝ)
  induction l generalizing c with
  | nil => simp [deploy, survival]
  | cons a l ih =>
    rw [deploy, survival_append, ih]
    have hh : survival M (List.replicate a c) x = (a : ℝ) * underLetter M c x := by
      simp [survival, nsmul_eq_mul]
    rw [hh, underLetter_ceil hM]
    change (a : ℝ) * (if d ≤ c then 1 else 0) + ((l.drop (d - (c+1))).sum : ℝ) = _
    by_cases hc : d ≤ c
    · rw [if_pos hc, Nat.sub_eq_zero_of_le hc, Nat.sub_eq_zero_of_le (hc.trans (Nat.le_succ _))]
      simp [List.sum_cons]
    · rw [if_neg hc, show d - c = (d - (c+1)) + 1 by omega]
      simp

private theorem RowData.shape_next {r q : RowData} {c : ℕ} (hrq : q.entries = r.rawNext c)
    {x : ℝ} (hx : 0 < x) :
    q.shape x = ((r.entries.drop (⌈x * (q.top : ℝ)⌉₊ - c)).sum : ℝ) / (q.count : ℝ) := by
  unfold RowData.shape
  congr 1
  rw [hrq, RowData.rawNext, survival_reverse, survival_filter_pos hx, survival_deploy q.top_pos]

private theorem RowData.next_count_bounds {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) :
    q.count ≤ r.mass ∧ r.mass ≤ q.count + r.top := by
  have ht := r.top_le_mass
  rw [r.next_count hc hrq]
  have hc' : 1 - c = 0 ∨ 1 - c = 1 := by omega
  rcases hc' with h | h <;> simp [h] <;> omega

private theorem RowData.threshold_distance {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) {x : ℝ} (hx : x ∈ unitI) (hx0 : 0 < x) :
    |((⌈x * (q.top : ℝ)⌉₊ - c : ℕ) : ℝ) - x * (r.count : ℝ)| ≤ 1 := by
  let d := ⌈x * (q.top : ℝ)⌉₊
  have hM : 0 < (q.top : ℝ) := by exact_mod_cast q.top_pos
  have hp := mul_pos hx0 hM
  have hceil_lo : x * (q.top : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hceil_hi : (d : ℝ) < x * (q.top : ℝ) + 1 := Nat.ceil_lt_add_one hp.le
  have hcd : c ≤ d := by
    have hd : 0 < (d : ℝ) := hp.trans_le hceil_lo
    have hd' : 0 < d := by exact_mod_cast hd
    omega
  have hTop : (q.top : ℝ) = (r.count : ℝ) - 1 + (c : ℝ) := by
    rw [r.next_top hrq, Nat.cast_add, Nat.cast_sub r.count_pos, Nat.cast_one]
  rw [hTop] at hceil_lo hceil_hi
  have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : 0 ≤ (c : ℝ) := by positivity
  have hxmul := mul_nonneg hx.1 (sub_nonneg.mpr hc')
  have hxle := mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr hc')
  change |((d-c : ℕ) : ℝ) - x * r.count| ≤ 1
  rw [Nat.cast_sub hcd, abs_le]
  constructor <;> nlinarith only [hceil_lo, hceil_hi, hxmul, hxle, hc', hc0]

private noncomputable def RowData.scale (r q : RowData) : ℝ :=
  (q.count : ℝ) / ((r.count : ℝ) * (r.top : ℝ))

private theorem RowData.scale_pos (r q : RowData) : 0 < r.scale q := by
  unfold RowData.scale
  exact div_pos (by exact_mod_cast q.count_pos)
    (mul_pos (by exact_mod_cast r.count_pos) (by exact_mod_cast r.top_pos))

private theorem RowData.scale_le {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) : r.scale q ≤ area r.shape := by
  rw [RowData.scale, r.shape_area]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (RowData.next_count_bounds hc hrq).1) (by positivity)

private theorem RowData.shape_next_lower {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) {x : ℝ} (hx : x ∈ unitI) :
    1 - x / r.scale q - (r.top : ℝ) / q.count ≤ q.shape x := by
  by_cases hzero : x = 0
  · rw [hzero, q.shape_zero, zero_div, sub_zero]
    have h : 0 ≤ (r.top : ℝ) / q.count := by positivity
    linarith
  have hx0 := lt_of_le_of_ne hx.1 (Ne.symm hzero)
  let k := ⌈x * (q.top : ℝ)⌉₊ - c
  have he : q.shape x = ((r.entries.drop k).sum : ℝ) / q.count := RowData.shape_next hrq hx0
  have hk : (k : ℝ) ≤ x * (r.count : ℝ) + 1 := by
    have hh := (abs_le.mp (RowData.threshold_distance hc hrq hx hx0)).2
    change (k : ℝ) - x * (r.count : ℝ) ≤ 1 at hh
    linarith
  have hprefix : (r.entries.take k).sum ≤ k * r.top :=
    (sum_bound (fun a ha ↦ r.entry_le_top (List.mem_of_mem_take ha))).trans
      (Nat.mul_le_mul_right _ (by simp))
  have hs : (r.entries.take k).sum + (r.entries.drop k).sum = r.mass := by
    rw [← List.sum_append, List.take_append_drop]
    rfl
  have hmass : q.count ≤ (r.entries.drop k).sum + k * r.top := by
    have hh := (RowData.next_count_bounds hc hrq).1
    omega
  have hd : 0 < (q.count : ℝ) := by exact_mod_cast q.count_pos
  have hM0 : (r.top : ℝ) ≠ 0 := by exact_mod_cast r.top_pos.ne'
  have hP0 : (r.count : ℝ) ≠ 0 := by exact_mod_cast r.count_pos.ne'
  have he' : 1 - x / r.scale q - (r.top : ℝ) / q.count =
      ((q.count : ℝ) - (x * r.count + 1) * r.top) / q.count := by
    unfold RowData.scale
    field_simp [hd.ne', hM0, hP0]
    ring
  rw [he, he']
  apply div_le_div_of_nonneg_right _ hd.le
  have hh : (q.count : ℝ) ≤ ((r.entries.drop k).sum : ℝ) + (k : ℝ) * (r.top : ℝ) := by
    exact_mod_cast hmass
  linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg r.top)]

private theorem RowData.discrepancy {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) {x : ℝ} (hx : x ∈ unitI) :
    |q.shape x - transform r.shape x| ≤ 3 * (r.top : ℝ) / r.mass := by
  by_cases hzero : x = 0
  · rw [hzero, q.shape_zero, show transform r.shape 0 = 1 from transform_one_left r.profile le_rfl]
    simp only [sub_self, abs_zero]
    positivity
  have hx0 := lt_of_le_of_ne hx.1 (Ne.symm hzero)
  let k := ⌈x * (q.top : ℝ)⌉₊ - c
  let H : ℝ := (r.entries.drop k).sum
  let P : ℝ := r.count
  let Q : ℝ := q.count
  let M : ℝ := r.top
  let S : ℝ := r.mass
  have hP : 0 < P := by dsimp [P]; exact_mod_cast r.count_pos
  have hQ : 0 < Q := by dsimp [Q]; exact_mod_cast q.count_pos
  have hM : 0 < M := by dsimp [M]; exact_mod_cast r.top_pos
  have hS : 0 < S := by dsimp [S]; exact_mod_cast r.mass_pos
  have he : q.shape x = H / Q := RowData.shape_next hrq hx0
  have ht : transform r.shape ((k : ℝ) / P) = H / S := r.grid_value k
  have hδ := RowData.next_count_bounds hc hrq
  have hqs : Q ≤ S := by dsimp [Q,S]; exact_mod_cast hδ.1
  have hsq : S ≤ Q + M := by dsimp [S,Q,M]; exact_mod_cast hδ.2
  have h₁ : |q.shape x - H / S| ≤ M / S := by
    have he' : H / Q - H / S = (H / Q) * ((S - Q) / S) := by
      field_simp [hQ.ne', hS.ne']
    rw [he, he', ← he]
    have hnon := div_nonneg (sub_nonneg.mpr hqs) hS.le
    have hshape : q.shape x ∈ unitI := q.profile.range x hx
    rw [abs_of_nonneg (mul_nonneg hshape.1 hnon)]
    exact (mul_le_of_le_one_left hnon hshape.2).trans (div_le_div_of_nonneg_right (by linarith) hS.le)
  have h₂ : |H / S - transform r.shape x| ≤ M / S := by
    have hh := transform_abs_bound r.profile ((k : ℝ) / P) x
    change |transform r.shape ((k : ℝ) / P) - transform r.shape x| ≤ _ at hh
    rw [ht] at hh
    apply hh.trans
    have hdist := RowData.threshold_distance hc hrq hx hx0
    have hdist' : |(k : ℝ) / P - x| ≤ 1 / P := by
      rw [show (k : ℝ) / P - x = ((k : ℝ) - x * P) / P by
          field_simp [hP.ne'],
        abs_div, abs_of_pos hP]
      exact div_le_div_of_nonneg_right hdist hP.le
    refine (div_le_div_of_nonneg_right hdist' r.profile.pos.le).trans ?_
    change (1 / P) / area r.shape ≤ M / S
    rw [r.shape_area]
    dsimp [P,M,S] at *
    field_simp [hP.ne', hM.ne', hS.ne']
    exact le_rfl
  have htri := abs_sub_le (q.shape x) (H / S) (transform r.shape x)
  have hnon : 0 ≤ M / S := div_nonneg hM.le hS.le
  change _ ≤ 3 * M / S
  rw [mul_div_assoc]
  linarith

private def RowData.complete (r : RowData) : Prop :=
  ∀ a, 0 < a → a ≤ r.top → a ∈ r.entries

private theorem RowData.top_le_count {r : RowData} (hr : r.complete) : r.top ≤ r.count := by
  have hsub : Finset.Icc 1 r.top ⊆ r.entries.toFinset := by
    intro a ha
    have h := Finset.mem_Icc.mp ha
    exact List.mem_toFinset.mpr (hr a h.1 h.2)
  have hh := (Finset.card_le_card hsub).trans (List.toFinset_card_le r.entries)
  simpa [RowData.count] using hh

private theorem sum_finset_le_list (l : List ℕ) : (∑ a ∈ l.toFinset, a) ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.toFinset_cons, List.sum_cons]
    by_cases ha : a ∈ l.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      omega
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left ih a

private theorem RowData.mass_quadratic {r : RowData} (hr : r.complete) :
    r.top * (r.top + 1) ≤ 2 * r.mass := by
  have hsub : Finset.range (r.top+1) ⊆ insert 0 r.entries.toFinset := by
    intro a ha
    have hh := Finset.mem_range.mp ha
    rcases a with _ | a
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (hr (a+1) (by omega) (by omega)))
  have hz : 0 ∉ r.entries.toFinset := fun h ↦ (lt_irrefl 0) (r.positive _ (List.mem_toFinset.mp h))
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a _ _ ↦ Nat.zero_le a)
  rw [Finset.sum_insert hz, zero_add] at hh
  have hsum := hh.trans (sum_finset_le_list r.entries)
  have he : (∑ a ∈ Finset.range (r.top+1), a) * 2 = (r.top+1) * r.top := by
    rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel]
  calc
    r.top * (r.top + 1) = (∑ a ∈ Finset.range (r.top+1), a) * 2 := by rw [he, Nat.mul_comm]
    _ ≤ r.mass * 2 := Nat.mul_le_mul_right 2 hsum
    _ = 2 * r.mass := Nat.mul_comm _ _

private theorem RowData.count_next_ge {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) : r.count ≤ q.count + 1 := by
  have hs := (RowData.next_count_bounds hc hrq).2
  cases hl : r.entries with
  | nil => exact (r.nonempty hl).elim
  | cons a l =>
    have htail := sum_poslist (l := l) (fun x hx ↦ r.positive x (by rw [hl]; exact List.mem_cons_of_mem _ hx))
    simp only [RowData.mass, RowData.top, hl, List.sum_cons, List.headD_cons] at hs
    have he : r.count = l.length + 1 := by simp [RowData.count, hl]
    rw [he]
    omega

private theorem RowData.count_next_growth {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) (hr : r.complete) (ht : 4 ≤ r.top) : r.count + 1 ≤ q.count := by
  have hs := (RowData.next_count_bounds hc hrq).2
  have hA := hr (r.top-1) (by omega) (by omega)
  cases hl : r.entries with
  | nil => exact (r.nonempty hl).elim
  | cons a l =>
    have htail (x : ℕ) (hx : x ∈ l) : 0 < x := r.positive x (by rw [hl]; exact List.mem_cons_of_mem _ hx)
    have he : r.top = a := by simp [RowData.top, hl]
    rw [hl, he, List.mem_cons] at hA
    have hmem : a-1 ∈ l := hA.resolve_left (by omega)
    have hh := sum_poslist_of_mem hmem htail
    simp only [RowData.mass, hl, he, List.sum_cons] at hs
    have he' : r.count = l.length + 1 := by simp [RowData.count, hl]
    rw [he']
    omega

private theorem rows_grow (r : ℕ → RowData) (c : ℕ → ℕ)
    (hc : ∀ n, c n ≤ 1)
    (hn : ∀ n, (r (n+1)).entries = (r n).rawNext (c n))
    (hcomplete : ∀ n, (r n).complete)
    (hstart : ∃ n, 6 ≤ (r n).count) :
    Tendsto (fun n ↦ (r n).count) atTop atTop ∧ Tendsto (fun n ↦ (r n).top) atTop atTop := by
  obtain ⟨N, hN⟩ := hstart
  have hlow (j : ℕ) : 5+j ≤ (r (N+1+j)).count ∧ 4 ≤ (r (N+1+j)).top := by
    induction j with
    | zero =>
      simp only [Nat.add_zero]
      have hc' := RowData.count_next_ge (hc N) (hn N)
      have ht' := (r N).next_top (hn N)
      omega
    | succ j ih =>
      rw [← Nat.add_assoc (N+1) j 1]
      change 5+j+1 ≤ (r ((N+1+j)+1)).count ∧ 4 ≤ (r ((N+1+j)+1)).top
      have hg := RowData.count_next_growth (hc (N+1+j)) (hn (N+1+j)) (hcomplete _) ih.2
      have ht := (r (N+1+j)).next_top (hn (N+1+j))
      omega
  have hp : Tendsto (fun n ↦ (r n).count) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat (N+1)).mp
    apply tendsto_atTop_mono (f := fun n : ℕ ↦ n) _ tendsto_id
    intro n
    have hh := (hlow n).1
    simpa [Nat.add_comm n (N+1)] using (Nat.le_add_left n 5).trans hh
  refine ⟨hp, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  apply tendsto_atTop.2
  intro k
  filter_upwards [tendsto_atTop.1 hp (k+1)] with n hn'
  have ht := (r n).next_top (hn n)
  omega

private def row (w : Word) (n : ℕ) : Word := (Word.step^[n]) w

private theorem row_succ (w : Word) (n : ℕ) : row w (n + 1) = (row w n).step :=
  Function.iterate_succ_apply' _ _ _

private def width (w : Word) (n : ℕ) : ℕ := (row w n).letters.length

private theorem width_succ (w : Word) (n : ℕ) : width w (n + 1) = (row w n).letters.sum := by
  simp [width, row_succ, Word.step, deploy_length]

private theorem width_pos_of_unbounded (w : Word) (h : ¬ ∃ B : ℕ, ∀ n, width w n ≤ B)
    (n : ℕ) : 0 < width w n := by
  by_contra! hn
  have hz : (row w n).letters = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
  have htail (j : ℕ) : (row w (n + j)).letters = [] := by
    induction j with
    | zero => simpa using hz
    | succ j ih => rw [← Nat.add_assoc, row_succ]; simp [Word.step, ih, deploy]
  let B := (Finset.range n).sum (width w)
  apply h
  refine ⟨B, fun m ↦ ?_⟩
  by_cases hm : m < n
  · exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (width w j)) (Finset.mem_range.mpr hm)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hm)
    simp [width, htail]

private theorem sum_positiveLetters (l : List ℕ) : (positiveLetters l).sum = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : 0 < a
    · change ((a :: l).filter (fun a ↦ decide (0 < a))).sum = _
      rw [List.filter_cons, if_pos (decide_eq_true ha), List.sum_cons, List.sum_cons]
      exact congrArg (a+·) ih
    · have hzero : a = 0 := by omega
      subst a
      simpa [positiveLetters] using ih

private def Word.rowData (w : Word) (h : ∀ n, 0 < width w n) (n : ℕ) : RowData := by
  let l := positiveLetters (row w (n+1)).letters
  refine ⟨l, ?_, ?_, ?_⟩
  · apply positive_sorted
    rw [row_succ]
    exact (row w n).step_sorted
  · exact fun _ ha ↦ (mem_positiveLetters.mp ha).2
  · intro hn
    have hs : l.sum > 0 := by
      dsimp [l]
      rw [sum_positiveLetters, ← width_succ]
      exact h (n+2)
    rw [hn, List.sum_nil] at hs
    exact lt_irrefl _ hs

private theorem Word.rowData_mass (w : Word) (h : ∀ n, 0 < width w n) (n : ℕ) :
    (w.rowData h n).mass = width w (n+2) := by
  change (positiveLetters (row w (n+1)).letters).sum = _
  rw [sum_positiveLetters, width_succ]

private theorem Word.rowData_next (w : Word) (h : ∀ n, 0 < width w n) (n : ℕ) :
    (w.rowData h (n+1)).entries = (w.rowData h n).rawNext (row w (n+1)).offset := by
  change positiveLetters (row w (n+1+1)).letters =
    (positiveLetters (deploy (row w (n+1)).offset (positiveLetters (row w (n+1)).letters))).reverse
  rw [row_succ w (n+1)]
  apply Word.positive_step
  rw [row_succ]
  exact (row w n).step_sorted

private theorem Word.rowData_grow (w : Word) (hu : ¬ ∃ B : ℕ, ∀ n, width w n ≤ B)
    (hp : ∀ n, 0 < width w n) :
    Tendsto (fun n ↦ (w.rowData hp (n+1)).count) atTop atTop ∧
    Tendsto (fun n ↦ (w.rowData hp (n+1)).top) atTop atTop := by
  let r (n : ℕ) := w.rowData hp (n+1)
  let c (n : ℕ) := (row w (n+1+1)).offset
  have hr (n : ℕ) : (r (n+1)).entries = (r n).rawNext (c n) := w.rowData_next hp (n+1)
  have hcomplete (n : ℕ) : (r n).complete :=
    fun _ ha hb ↦ (w.rowData hp n).support_of_next (row w (n+1)).offset_le
      (w.rowData_next hp n) ha hb
  refine rows_grow r c (fun n ↦ (row w (n+1+1)).offset_le) hr hcomplete ?_
  by_contra! hstart
  let B := width w 0 + width w 1 + width w 2 + 36
  apply hu
  refine ⟨B, fun n ↦ ?_⟩
  rcases n with _ | _ | _ | n
  · dsimp [B]; omega
  · dsimp [B]; omega
  · dsimp [B]; omega
  change width w (n+3) ≤ B
  have hA : width w (n+3) = (r n).mass := (w.rowData_mass hp (n+1)).symm
  have hrn : (r n).count ≤ 6 := (hstart n).le
  have hM : (r n).top ≤ 6 := (r n).top_le_count (hcomplete n) |>.trans hrn
  have hS := (r n).mass_le.trans (Nat.mul_le_mul hrn hM)
  rw [hA]
  dsimp [B]
  omega

private noncomputable def RowData.loss (r : RowData) : ℝ := (r.top : ℝ) / (r.mass : ℝ)

private theorem RowData.loss_bound {r : RowData} (hr : r.complete) :
    r.loss ≤ 2 / (r.top : ℝ) := by
  have hM : 0 < (r.top : ℝ) := by exact_mod_cast r.top_pos
  have hS : 0 < (r.mass : ℝ) := by exact_mod_cast r.mass_pos
  have hq : (r.top : ℝ) * ((r.top : ℝ) + 1) ≤ 2 * (r.mass : ℝ) := by
    exact_mod_cast r.mass_quadratic hr
  unfold RowData.loss
  apply (div_le_div_iff₀ hS hM).mpr
  nlinarith

private theorem rows_loss_tendsto (r : ℕ → RowData) (hr : ∀ n, (r n).complete)
    (hm : Tendsto (fun n ↦ (r n).top) atTop atTop) :
    Tendsto (fun n ↦ (r n).loss) atTop (𝓝 0) := by
  have hm' : Tendsto (fun n ↦ ((r n).top : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hu : Tendsto (fun n ↦ 2 / ((r n).top : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, Function.comp_def] using ((tendsto_inv_atTop_zero.comp hm').const_mul (2 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall (fun n ↦ by unfold RowData.loss; positivity)
  · exact Eventually.of_forall (fun n ↦ RowData.loss_bound (hr n))

private theorem RowData.scale_and_eta {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) (hl : r.loss ≤ 1 / 5) :
    area r.shape / 2 ≤ r.scale q ∧ (r.top : ℝ) / q.count ≤ 1 / 4 := by
  have hM : 0 < (r.top : ℝ) := by exact_mod_cast r.top_pos
  have hP : 0 < (r.count : ℝ) := by exact_mod_cast r.count_pos
  have hQ : 0 < (q.count : ℝ) := by exact_mod_cast q.count_pos
  have hS : 0 < (r.mass : ℝ) := by exact_mod_cast r.mass_pos
  have hs : (r.mass : ℝ) ≤ (q.count : ℝ) + (r.top : ℝ) := by
    exact_mod_cast (RowData.next_count_bounds hc hrq).2
  have hl' : (r.top : ℝ) ≤ (1 / 5 : ℝ) * (r.mass : ℝ) := (div_le_iff₀ hS).mp hl
  constructor
  · rw [r.shape_area, RowData.scale, div_right_comm]
    exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hP.le hM.le)
  · exact (div_le_iff₀ hQ).mpr (by linarith)

private theorem RowData.step_area {r q : RowData} {c : ℕ} (hc : c ≤ 1)
    (hrq : q.entries = r.rawNext c) (hl : r.loss ≤ 1 / 5) : area r.shape / 16 ≤ area q.shape := by
  obtain ⟨hB, hη⟩ := RowData.scale_and_eta hc hrq hl
  let B := r.scale q
  have hB0 : 0 < B := r.scale_pos q
  have hB1 : B ≤ 1 := (RowData.scale_le hc hrq).trans r.profile.area_le_one
  have hsmall : B / 4 ∈ unitI := ⟨by positivity, by linarith⟩
  have hint := integrate_lower_rectangle q.profile.anti (fun x hx ↦ (q.profile.range x hx).1)
    hsmall (m := 1 / 2) (fun x hx ↦ ?_)
  · change B / 4 * (1 / 2 : ℝ) ≤ area q.shape at hint
    change area r.shape / 2 ≤ B at hB
    linarith
  · have hhi := RowData.shape_next_lower hc hrq (between_unit unit_zero hsmall hx)
    have hdiv : x / B ≤ 1 / 4 := (div_le_iff₀ hB0).mpr (by linarith [hx.2])
    change 1 - x / B - (r.top : ℝ) / q.count ≤ q.shape x at hhi
    change (1 / 2 : ℝ) ≤ q.shape x
    linarith

private theorem RowData.two_step_area {r q z : RowData} {c d : ℕ}
    (hc : c ≤ 1) (hd : d ≤ 1) (hrq : q.entries = r.rawNext c) (hqz : z.entries = q.rawNext d)
    (hl : r.loss ≤ 1 / 5) :
    area r.shape / (128 * area q.shape) - 3 * q.loss ≤ area z.shape := by
  obtain ⟨hB, hη⟩ := RowData.scale_and_eta hc hrq hl
  have hscale : r.scale q ∈ unitI := ⟨(r.scale_pos q).le,
    (RowData.scale_le hc hrq).trans r.profile.area_le_one⟩
  have hT := transform_area_from_slope q.profile hscale hη
    (fun x hx ↦ RowData.shape_next_lower hc hrq hx)
  have he : area (transform q.shape) - area z.shape ≤ 3 * q.loss := by
    apply area_sub_le (q.profile.next.int unit_zero unit_one) (z.profile.int unit_zero unit_one)
    intro x hx
    have h := (abs_le.mp (RowData.discrepancy hd hqz hx)).1
    change transform q.shape x - z.shape x ≤ 3 * q.loss
    unfold RowData.loss
    rw [← mul_div_assoc]
    linarith
  have hqA : 0 < area q.shape := q.profile.pos
  have hhalf : area r.shape / (128 * area q.shape) ≤ r.scale q / (64 * area q.shape) := by
    have h := div_le_div_of_nonneg_right hB (by positivity : (0 : ℝ) ≤ 64 * area q.shape)
    rw [div_div, show (2 : ℝ) * (64 * area q.shape) = 128 * area q.shape by ring] at h
    exact h
  change r.scale q / (64 * area q.shape) ≤ area (transform q.shape) at hT
  linarith

private theorem RowData.area_inv_top (r : RowData) : 1 / (r.top : ℝ) ≤ area r.shape := by
  have hP : 0 < (r.count : ℝ) := by exact_mod_cast r.count_pos
  have hM : 0 < (r.top : ℝ) := by exact_mod_cast r.top_pos
  have hA : (r.count : ℝ) ≤ (r.mass : ℝ) := by exact_mod_cast r.count_le_mass
  rw [r.shape_area, ← div_div]
  exact div_le_div_of_nonneg_right ((one_le_div hP).mpr hA) hM.le

private theorem RowData.sqrt_loss_bound {r q : RowData} {c : ℕ}
    (hrq : q.entries = r.rawNext c) (hr : r.complete) (hq : q.complete)
    (hlarge : (1536 : ℝ)^2 ≤ (r.top : ℝ)) :
    3 * q.loss ≤ Real.sqrt (area r.shape) / 128 := by
  let M : ℝ := r.top
  let N : ℝ := q.top
  let A := area r.shape
  have hM : 0 < M := by dsimp [M]; exact_mod_cast r.top_pos
  have hN : 0 < N := by dsimp [N]; exact_mod_cast q.top_pos
  have ht : r.top ≤ q.top + 1 := by
    have h := r.top_le_count hr
    have h' := r.next_top hrq
    omega
  have ht' : M ≤ N + 1 := by dsimp [M,N]; exact_mod_cast ht
  have hg : 2 ≤ M := (by norm_num : (2:ℝ) ≤ 1536^2).trans hlarge
  have hsmall : 6 / N ≤ 12 / M := (div_le_div_iff₀ hN hM).mpr (by linarith)
  have hi : 1 ≤ A*M := (div_le_iff₀ hM).mp r.area_inv_top
  have hp := mul_le_mul_of_nonneg_right hi hM.le
  have hsq : (Real.sqrt A * M)^2 = A * M * M := by
    have hA : 0 ≤ A := r.profile.pos.le
    rw [mul_pow, Real.sq_sqrt hA]
    ring
  have hlarge' : (1536 : ℝ) ≤ Real.sqrt A * M := by
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg (Real.sqrt_nonneg A) hM.le)).mp
    rw [hsq]
    change (1536 : ℝ)^2 ≤ M at hlarge
    linarith
  have hh : 12 / M ≤ Real.sqrt A / 128 := by
    apply (div_le_iff₀ hM).mpr
    nlinarith only [hlarge']
  change 3 * q.loss ≤ Real.sqrt A / 128
  calc
    _ ≤ 3 * (2 / N) := mul_le_mul_of_nonneg_left (RowData.loss_bound hq) (by norm_num)
    _ = 6 / N := by ring
    _ ≤ _ := hsmall.trans hh

private theorem sqrt_from_two_bounds {a b z e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : b / 16 ≤ z) (h₂ : a / (128*b) - e ≤ z) (he : e ≤ Real.sqrt a / 128) :
    Real.sqrt a / 128 ≤ z := by
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos_of_pos ha
  rcases le_total (s / 4) b with hn | hn
  · linarith
  · have hh : s / 64 ≤ a / (128*b) := by
      apply (le_div_iff₀ (mul_pos (by norm_num) hb)).mpr
      have hm := mul_le_mul_of_nonneg_right hn hs.le
      have heq : s * s = a := Real.mul_self_sqrt ha.le
      nlinarith only [hm, heq, ha]
    change e ≤ s / 128 at he
    linarith

private theorem lower_of_sqrt_recurrence {A : ℕ → ℝ} (hA : ∀ n, 0 < A n)
    (hr : ∀ᶠ n in atTop, Real.sqrt (A n) / 128 ≤ A (n+2)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ A n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  let δ := min (A N) (min (A (N+1)) (1 / 128^2))
  have hδ : 0 < δ := lt_min (hA N) (lt_min (hA (N+1)) (by norm_num))
  have hUpper : δ ≤ 1 / 128^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hroot : δ ≤ Real.sqrt δ / 128 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 128)).mpr
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg δ)).mp
    rw [Real.sq_sqrt hδ.le]
    have hm := mul_le_mul_of_nonneg_right hUpper hδ.le
    nlinarith only [hm]
  have htail (j : ℕ) : δ ≤ A (N+j) := by
    induction j using Nat.twoStepInduction with
    | zero => simp [δ]
    | one => exact (min_le_right _ _).trans (min_le_left _ _)
    | more j h₀ _ =>
      rw [← Nat.add_assoc]
      exact hroot.trans ((div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h₀) (by norm_num)).trans
        (hN _ (Nat.le_add_right _ _)))
  refine ⟨δ, hδ, eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact htail j

private theorem rows_area_tendsto (r : ℕ → RowData) (c : ℕ → ℕ)
    (hc : ∀ n, c n ≤ 1) (hr : ∀ n, (r (n+1)).entries = (r n).rawNext (c n))
    (hcomp : ∀ n, (r n).complete) (hM : Tendsto (fun n ↦ (r n).top) atTop atTop) :
    Tendsto (fun n ↦ area (r n).shape) atTop (𝓝 mallows) := by
  let A (n : ℕ) := area (r n).shape
  let e (n : ℕ) := 3 * (r n).loss
  have hel := rows_loss_tendsto r hcomp hM
  have he : Tendsto e atTop (𝓝 0) := by simpa [e] using hel.const_mul (3 : ℝ)
  have hη : ∀ᶠ n in atTop, (r n).loss ≤ 1/5 :=
    (hel.eventually_lt tendsto_const_nhds (by norm_num)).mono (fun _ h ↦ h.le)
  have hη' : ∀ᶠ n in atTop, (r (n+1)).loss ≤ 1/5 := (tendsto_add_atTop_nat 1).eventually hη
  have hB : ∀ᶠ n in atTop, (1536:ℝ)^2 ≤ ((r n).top : ℝ) :=
    (tendsto_atTop.1 (tendsto_natCast_atTop_atTop.comp hM)) _
  have hroot : ∀ᶠ n in atTop, Real.sqrt (A n) / 128 ≤ A (n+2) := by
    filter_upwards [hη, hη', hB] with n hn hn' hnB
    exact sqrt_from_two_bounds (r n).profile.pos (r (n+1)).profile.pos
      (RowData.step_area (hc (n+1)) (hr (n+1)) hn')
      (RowData.two_step_area (hc n) (hc (n+1)) (hr n) (hr (n+1)) hn)
      (RowData.sqrt_loss_bound (hr n) (hcomp n) (hcomp (n+1)) hnB)
  obtain ⟨δ, hδ, hlow⟩ := lower_of_sqrt_recurrence (fun n ↦ (r n).profile.pos) hroot
  obtain ⟨N, hN⟩ := eventually_atTop.mp hlow
  apply (tendsto_add_atTop_iff_nat N).mp
  apply Profile.tendsto_mallows (p := fun n ↦ (r (n+N)).profile) (e := fun n ↦ e (n+N)) hδ
    (fun n ↦ hN _ (Nat.le_add_left N n)) (he.comp (tendsto_add_atTop_nat N))
  intro n x hx
  rw [show n+1+N = (n+N)+1 by omega]
  change |(r ((n+N)+1)).shape x - transform (r (n+N)).shape x| ≤ e (n+N)
  simpa [e, RowData.loss, mul_div_assoc] using RowData.discrepancy (hc (n+N)) (hr (n+N)) hx

private theorem levine_natAbs (w : Word) (n : ℕ) : (levine w n).natAbs = width w n := by
  change (row w n).signedLength.natAbs = (row w n).letters.length
  unfold Word.signedLength
  split <;> simp

private theorem ratio_width (w : Word) (n : ℕ) :
    (levine w (n + 2) : ℝ) / ((levine w (n + 1) : ℝ) * (levine w n : ℝ)) =
      (width w (n + 2) : ℝ) / ((width w (n + 1) : ℝ) * (width w n : ℝ)) := by
  have he : (row w (n + 2)).negExp =
      xor (row w (n + 1)).negExp (row w n).negExp := by
    rw [show n + 2 = (n + 1) + 1 by omega, row_succ w (n + 1)]
    change xor (row w (n + 1)).negExp (row w (n + 1)).negBase = _
    rw [show (row w (n + 1)).negBase = (row w n).negExp by rw [row_succ]; rfl]
  change ((row w (n + 2)).signedLength : ℝ) /
    (((row w (n + 1)).signedLength : ℝ) * ((row w n).signedLength : ℝ)) = _
  unfold Word.signedLength
  rw [he]
  cases h₀ : (row w n).negExp <;> cases h₁ : (row w (n + 1)).negExp <;> simp [width]

private theorem ratio_one {x y e : ℕ → ℝ} (hy : ∀ n, 0 < y n) (hle : ∀ n, x n ≤ y n)
    (hge : ∀ n, y n ≤ x n + e n) (he : Tendsto (fun n ↦ e n / y n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ x n / y n) atTop (𝓝 1) := by
  have hL : Tendsto (fun n ↦ 1 - e n / y n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    have hEq : 1 - e n / y n = (y n - e n) / y n := by rw [sub_div, div_self (hy n).ne']
    rw [hEq]
    exact div_le_div_of_nonneg_right (by linarith [hge n]) (hy n).le
  · exact Eventually.of_forall fun n ↦ (div_le_one (hy n)).mpr (hle n)

private theorem widths_tendsto_mallows (w : Word) (hu : ¬ ∃ B : ℕ, ∀ n, width w n ≤ B) :
    Tendsto (fun n ↦ (width w (n+2) : ℝ) /
      ((width w (n+1) : ℝ) * (width w n : ℝ))) atTop (𝓝 mallows) := by
  let hp := width_pos_of_unbounded w hu
  let r (n : ℕ) := w.rowData hp n
  let c (n : ℕ) := (row w (n+1)).offset
  have hc (n : ℕ) : c n ≤ 1 := (row w (n+1)).offset_le
  have hr (n : ℕ) : (r (n+1)).entries = (r n).rawNext (c n) := w.rowData_next hp n
  have hcomplete (n : ℕ) : (r (n+1)).complete :=
    fun a ha hb ↦ (r n).support_of_next (hc n) (hr n) ha hb
  have hP : Tendsto (fun n ↦ (r n).count) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mp (w.rowData_grow hu hp).1
  have hM : Tendsto (fun n ↦ (r (n+1)).top) atTop atTop := (w.rowData_grow hu hp).2
  have hA : Tendsto (fun n ↦ area (r (n+1)).shape) atTop (𝓝 mallows) :=
    rows_area_tendsto (fun n ↦ r (n+1)) (fun n ↦ c (n+1)) (fun n ↦ hc (n+1))
      (fun n ↦ hr (n+1)) hcomplete hM
  have hE' := rows_loss_tendsto (fun n ↦ r (n+1)) hcomplete hM
  have hE : Tendsto (fun n ↦ (r n).loss) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hE'
  have hQ : Tendsto (fun n ↦ ((r (n+1)).count : ℝ) / (width w (n+2) : ℝ)) atTop (𝓝 1) := by
    have hR : Tendsto (fun n ↦ ((r (n+1)).count : ℝ) / ((r n).mass : ℝ)) atTop (𝓝 1) :=
      ratio_one (fun n ↦ by exact_mod_cast (r n).mass_pos)
        (fun n ↦ by exact_mod_cast (RowData.next_count_bounds (hc n) (hr n)).1)
        (fun n ↦ by exact_mod_cast (RowData.next_count_bounds (hc n) (hr n)).2) hE
    simpa only [r, Word.rowData_mass] using hR
  have htop : Tendsto (fun n ↦ ((r (n+1)).top : ℝ) / ((r n).count : ℝ)) atTop (𝓝 1) := by
    have hP' : Tendsto (fun n ↦ ((r n).count : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hP
    have he : Tendsto (fun n ↦ (1 : ℝ) / (r n).count) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hP'
    refine ratio_one (e := fun _ ↦ 1) (fun n ↦ by exact_mod_cast (r n).count_pos) ?_ ?_ he
    · intro n
      have hh := (r n).next_top (hr n)
      have h := hc n
      have hp' := (r n).count_pos
      have hh' : (r (n+1)).top ≤ (r n).count := by omega
      exact_mod_cast hh'
    · intro n
      have hh := (r n).next_top (hr n)
      have hh' : (r n).count ≤ (r (n+1)).top + 1 := by omega
      exact_mod_cast hh'
  have hprev : Tendsto (fun n ↦ ((r n).count : ℝ) / (width w (n+1) : ℝ)) atTop (𝓝 1) :=
    (tendsto_add_atTop_iff_nat 1).mp hQ
  have hT : Tendsto (fun n ↦ ((r (n+1)).top : ℝ) / (width w (n+1) : ℝ)) atTop (𝓝 1) := by
    have ht := htop.mul hprev
    rw [one_mul] at ht
    convert ht using 1
    funext n
    have hP0 : ((r n).count : ℝ) ≠ 0 := by exact_mod_cast (r n).count_pos.ne'
    field_simp [hP0]
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := (hA.mul hQ).mul hT
  rw [mul_one, mul_one] at ht
  convert ht using 1
  funext n
  rw [(r (n+1)).shape_area]
  have he : (r (n+1)).mass = width w (n+3) := w.rowData_mass hp (n+1)
  rw [he]
  have hP0 : ((r (n+1)).count : ℝ) ≠ 0 := by exact_mod_cast (r (n+1)).count_pos.ne'
  have hM0 : ((r (n+1)).top : ℝ) ≠ 0 := by exact_mod_cast (r (n+1)).top_pos.ne'
  have hL0 : (width w (n+1) : ℝ) ≠ 0 := by exact_mod_cast (hp (n+1)).ne'
  have hL1 : (width w (n+2) : ℝ) ≠ 0 := by exact_mod_cast (hp (n+2)).ne'
  field_simp [hP0, hM0, hL0, hL1]

theorem solved :
    ∀ w : Word, (∃ B : ℕ, ∀ n : ℕ, (levine w n).natAbs ≤ B) ∨
      Tendsto (fun n : ℕ ↦ (levine w (n+2) : ℝ) /
        ((levine w (n+1) : ℝ) * (levine w n : ℝ))) atTop (𝓝 mallows) := by
  intro w
  by_cases hb : ∃ B : ℕ, ∀ n, width w n ≤ B
  · exact Or.inl (by simpa [levine_natAbs] using hb)
  · exact Or.inr (by simpa only [ratio_width] using widths_tendsto_mallows w hb)

end LevineMallows

namespace LevineBridge

open Set Filter LevineMallows OMA.S_levine_homogeneous_limit
open scoped Topology Interval

/-- Letters with constant signs: `e` for negative exponents and `b` for negative letters. -/
private def spell (e b : Bool) (l : List ℕ) : List (ℤ × Bool) :=
  l.map fun a : ℕ => (if b then -(a : ℤ) else (a : ℤ), !e)

private def encode (w : Word) : FreeGroup ℤ :=
  FreeGroup.mk (spell w.negExp w.negBase w.letters)

private theorem reduce_const {c : Bool} :
    ∀ L : List (ℤ × Bool), (∀ p ∈ L, p.2 = c) → FreeGroup.reduce L = L
  | [], _ => rfl
  | x :: L, h => by
    have ih := reduce_const L fun p hp => h p (List.mem_cons_of_mem _ hp)
    rw [FreeGroup.reduce.cons, ih]
    cases L with
    | nil => rfl
    | cons y L =>
      have hx := h x (by simp)
      have hy := h y (by simp)
      have hn : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
        rintro ⟨-, h2⟩
        rw [hx, hy] at h2
        cases c <;> simp at h2
      simp only [if_neg hn]

private theorem spell_flag (e b : Bool) (l : List ℕ) : ∀ p ∈ spell e b l, p.2 = !e := by
  intro p hp
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hp
  rfl

private theorem toWord_spell (e b : Bool) (l : List ℕ) :
    (FreeGroup.mk (spell e b l)).toWord = spell e b l := by
  rw [FreeGroup.toWord_mk]
  exact reduce_const _ (spell_flag e b l)

private theorem mk_cons (p : ℤ × Bool) (L : List (ℤ × Bool)) :
    FreeGroup.mk (p :: L) = FreeGroup.mk [p] * FreeGroup.mk L := by
  rw [FreeGroup.mul_mk]
  rfl

private theorem mk_pow (p : ℤ × Bool) (a : ℕ) :
    (FreeGroup.mk [p]) ^ a = FreeGroup.mk (List.replicate a p) := by
  induction a with
  | zero => rfl
  | succ a ih => rw [pow_succ', ih, List.replicate_succ, mk_cons p (List.replicate a p)]

private theorem of_inv (x : ℤ) : (FreeGroup.of x)⁻¹ = FreeGroup.mk [(x, false)] := rfl

private theorem of_pow (x : ℤ) (a : ℕ) :
    FreeGroup.of x ^ (a : ℤ) = FreeGroup.mk (List.replicate a (x, true)) := by
  rw [zpow_natCast]
  exact mk_pow (x, true) a

private theorem of_pow_neg (x : ℤ) (a : ℕ) :
    FreeGroup.of x ^ (-(a : ℤ)) = FreeGroup.mk (List.replicate a (x, false)) := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, of_inv]
  exact mk_pow (x, false) a

private theorem gamma_pos (b : Bool) : ∀ (l : List ℕ) (z : ℕ),
    gammaAux (z : ℤ) (spell false b l) =
      FreeGroup.mk ((deploy z l).map fun i : ℕ => ((i : ℤ), !b))
  | [], _ => rfl
  | a :: l, z => by
    have ih := gamma_pos b l (z + 1)
    rw [Nat.cast_add, Nat.cast_one] at ih
    have h : gammaAux (z : ℤ) (spell false b (a :: l)) =
        FreeGroup.of (z : ℤ) ^ (if b then -(a : ℤ) else (a : ℤ)) *
          gammaAux ((z : ℤ) + 1) (spell false b l) := rfl
    rw [h, ih, deploy, List.map_append, List.map_replicate, ← FreeGroup.mul_mk]
    cases b
    · exact congrArg (· * _) (of_pow z a)
    · exact congrArg (· * _) (of_pow_neg z a)

private theorem gamma_neg (b : Bool) : ∀ (l : List ℕ) (i : ℕ),
    gammaAux (1 - (i : ℤ)) (spell true b l) =
      FreeGroup.mk ((deploy i l).map fun j : ℕ => (-(j : ℤ), b))
  | [], _ => rfl
  | a :: l, i => by
    have ih := gamma_neg b l (i + 1)
    have h1 : (1 : ℤ) - ((i + 1 : ℕ) : ℤ) = 1 - (i : ℤ) - 1 := by push_cast; ring
    have h2 : (1 : ℤ) - (i : ℤ) - 1 = -(i : ℤ) := by ring
    rw [h1] at ih
    have h : gammaAux (1 - (i : ℤ)) (spell true b (a :: l)) =
        FreeGroup.of (1 - (i : ℤ) - 1) ^ (-(if b then -(a : ℤ) else (a : ℤ))) *
          gammaAux (1 - (i : ℤ) - 1) (spell true b l) := rfl
    rw [h, ih, h2, deploy, List.map_append, List.map_replicate, ← FreeGroup.mul_mk]
    cases b
    · exact congrArg (· * _) (of_pow_neg (-(i : ℤ)) a)
    · refine congrArg (· * _) ?_
      rw [if_pos rfl, neg_neg]
      exact of_pow (-(i : ℤ)) a

private theorem bar_mk (L : List (ℤ × Bool)) :
    bar (FreeGroup.mk L) = FreeGroup.mk (L.map fun p => (p.1, !p.2)) := by
  induction L with
  | nil => exact map_one bar
  | cons p L ih =>
    rw [mk_cons, map_mul, ih, List.map_cons, mk_cons (p.1, !p.2)]
    congr 1
    obtain ⟨x, c⟩ := p
    have hx : bar (FreeGroup.of x) = (FreeGroup.of x)⁻¹ := FreeGroup.lift_apply_of
    cases c
    · change bar (FreeGroup.of x)⁻¹ = _
      rw [map_inv, hx, inv_inv]
      rfl
    · exact hx

private theorem reverse_mk (L : List (ℤ × Bool)) :
    reverseWord (FreeGroup.mk L) = FreeGroup.mk L.reverse := by
  rw [reverseWord, bar_mk, FreeGroup.inv_mk, FreeGroup.invRev, List.map_map]
  congr 2
  exact (List.map_congr_left fun p _ => by simp).trans (List.map_id L)

private theorem encode_step (w : Word) : encode w.step = levineOp (encode w) := by
  obtain ⟨e, b, l⟩ := w
  rw [levineOp, golombic, encode, encode, toWord_spell]
  cases e
  · have h := gamma_pos b l 1
    rw [Nat.cast_one] at h
    change _ = reverseWord (gammaAux 1 (spell false b l))
    rw [h, reverse_mk, ← List.map_reverse]
    cases b <;> rfl
  · have h := gamma_neg b l 0
    rw [Nat.cast_zero, sub_zero] at h
    change _ = reverseWord (gammaAux 1 (spell true b l))
    rw [h, reverse_mk, ← List.map_reverse]
    cases b <;> rfl

private theorem length_encode (w : Word) : wordLength (encode w) = w.signedLength := by
  obtain ⟨e, b, l⟩ := w
  rw [wordLength, encode, toWord_spell, Word.signedLength]
  induction l with
  | nil => cases e <;> rfl
  | cons a l ih =>
    simp only [spell, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]
    cases e <;> simp <;> ring

private theorem number_encode (w : Word) (n : ℕ) : levineNumber (encode w) n = levine w n := by
  have h : Function.Semiconj encode Word.step levineOp := encode_step
  rw [levineNumber, ← (h.iterate_right n) w, length_encode]
  rfl

private theorem exists_encode {w : FreeGroup ℤ} (h : IsHomogeneous w) :
    ∃ v : Word, encode v = w := by
  have key : ∀ e b : Bool,
      (∀ p ∈ w.toWord, (if b then -(p.1.natAbs : ℤ) else (p.1.natAbs : ℤ)) = p.1) →
      (∀ p ∈ w.toWord, p.2 = !e) → ∃ v : Word, encode v = w := by
    intro e b hb he
    refine ⟨⟨e, b, w.toWord.map fun p => p.1.natAbs⟩, ?_⟩
    have hs : spell e b (w.toWord.map fun p => p.1.natAbs) = w.toWord := by
      rw [spell, List.map_map]
      refine (List.map_congr_left fun p hp => ?_).trans (List.map_id _)
      exact Prod.ext (hb p hp) (he p hp).symm
    rw [encode, hs, FreeGroup.mk_toWord]
  obtain ⟨hb | hb, he | he⟩ := h
  · exact key false false (fun p hp => Int.natAbs_of_nonneg (hb p hp)) he
  · exact key true false (fun p hp => Int.natAbs_of_nonneg (hb p hp)) he
  · exact key false true (fun p hp => by
      have := hb p hp
      rw [if_pos rfl]
      omega) he
  · exact key true true (fun p hp => by
      have := hb p hp
      rw [if_pos rfl]
      omega) he

private theorem unit_uIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one

private theorem iterate_eq (n : ℕ) :
    EqOn (stribolicIterate (n + 1)) (transform^[n] linearProfile) (Icc 0 1) := by
  induction n with
  | zero =>
    intro x hx
    simp [stribolicIterate, stribolicTransform, linearProfile, max_eq_left hx.1]
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    change (∫ t in (0 : ℝ)..1, max (stribolicIterate (n + 1) t - x) 0) /
      (∫ t in (0 : ℝ)..1, stribolicIterate (n + 1) t) = _
    rw [transform, area, max_eq_left hx.1]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [unit_uIcc] at ht
      simp only [ih ht]
    · refine intervalIntegral.integral_congr fun t ht => ?_
      rw [unit_uIcc] at ht
      exact ih ht

private theorem area_eq (n : ℕ) :
    (∫ x in (0 : ℝ)..1, stribolicIterate (n + 1) x) = area (transform^[n] linearProfile) := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [unit_uIcc] at ht
  exact iterate_eq n ht

private theorem iterate_nonneg (n : ℕ) (x : ℝ) : 0 ≤ stribolicIterate n x := by
  induction n generalizing x with
  | zero => exact zero_le_one
  | succ n ih =>
    exact div_nonneg
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => le_max_right _ _)
      (intervalIntegral.integral_nonneg zero_le_one fun t _ => ih t)

private theorem first_area : area linearProfile ≤ 1 := by
  have hc : Continuous linearProfile := by
    unfold linearProfile
    fun_prop
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (hc.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1)
    (g := fun _ => (1 : ℝ)) (fun x _ => by
      refine max_le ?_ zero_le_one
      linarith [le_max_right x 0])
  simpa [area] using h

private theorem constant_eq : mallowsConstant = mallows := by
  have h0 : ∀ n, 0 ≤ ∫ x in (0 : ℝ)..1, stribolicIterate n x := fun n =>
    intervalIntegral.integral_nonneg zero_le_one fun t _ => iterate_nonneg n t
  have hb : BddBelow (range fun n : ℕ => ∫ x in (0 : ℝ)..1, stribolicIterate n x) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact h0 n⟩
  have hc : BddBelow (range fun n : ℕ => area (transform^[n] linearProfile)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (h0 (n + 1)).trans_eq (area_eq n)⟩
  refine le_antisymm (le_ciInf fun n => (ciInf_le hb (n + 1)).trans_eq (area_eq n))
    (le_ciInf fun n => ?_)
  cases n with
  | zero =>
    refine (ciInf_le hc 0).trans (first_area.trans_eq ?_)
    simp [stribolicIterate]
  | succ n => exact (ciInf_le hc n).trans_eq (area_eq n).symm

theorem solved : ∀ w : FreeGroup ℤ, IsHomogeneous w →
    (∃ C : ℤ, ∀ n : ℕ, |levineNumber w n| ≤ C) ∨
      Tendsto (fun n : ℕ => (levineNumber w (n + 2) : ℝ) /
        ((levineNumber w (n + 1) : ℝ) * (levineNumber w n : ℝ))) atTop (𝓝 mallowsConstant) := by
  intro w hw
  obtain ⟨v, rfl⟩ := exists_encode hw
  simp only [number_encode, constant_eq]
  refine (LevineMallows.solved v).imp (fun ⟨B, hB⟩ => ⟨B, fun n => ?_⟩) id
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hB n

end LevineBridge

theorem OMA.solution : type_of% @OMA.S_levine_homogeneous_limit.main :=
  LevineBridge.solved

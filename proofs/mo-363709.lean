import OMAStatements.S_mo_363709

open OMA.S_mo_363709

namespace OMA.P363709

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {vK : K → ℝ}

/-! ### Signed seminorms -/

theorem x_neg_one (x : RealAn K A vK) : x.toFun (-1) = -1 := by
  have h1 : x.toFun (-1) * x.toFun (-1) = 1 := by rw [← x.map_mul, neg_one_mul, neg_neg, x.map_one]
  have h2 := x.min_le_add 1 (-1)
  rw [add_neg_cancel, x.map_zero, x.map_one] at h2
  rcases mul_self_eq_one_iff.1 h1 with h | h
  · rw [h, min_self] at h2; linarith
  · exact h

theorem x_neg (x : RealAn K A vK) (f : A) : x.toFun (-f) = -x.toFun f := by
  rw [← neg_one_mul, x.map_mul, x_neg_one, neg_one_mul]

theorem x_abs (x : RealAn K A vK) (f g : A) : |x.toFun (f + g)| ≤ max |x.toFun f| |x.toFun g| := by
  have h1 := x.min_le_add f g
  have h2 := x.add_le_max f g
  rw [abs_le]
  constructor
  · rcases min_choice (x.toFun f) (x.toFun g) with h | h
    · rw [h] at h1
      have := neg_abs_le (x.toFun f)
      have := le_max_left |x.toFun f| |x.toFun g|
      linarith
    · rw [h] at h1
      have := neg_abs_le (x.toFun g)
      have := le_max_right |x.toFun f| |x.toFun g|
      linarith
  · exact h2.trans (max_le_max (le_abs_self _) (le_abs_self _))

theorem x_dom (x : RealAn K A vK) (f g : A) (hf : 0 < x.toFun f) (hg : 0 < x.toFun g) :
    x.toFun f ≤ x.toFun (f + g) := by
  have h := x.add_le_max (f + g) (-g)
  rw [add_neg_cancel_right, x_neg] at h
  rcases le_max_iff.1 h with h | h
  · exact h
  · linarith

theorem ev_cont (f : A) : Continuous fun x : RealAn K A vK => x.toFun f :=
  (continuous_apply f).comp continuous_induced_dom

/-! ### Fractions in the value fields -/

section
variable (D : ValueFields K A vK) (x : RealAn K A vK)

theorem ι_ne {f : A} (h : x.toFun f ≠ 0) : D.ι x f ≠ 0 := by
  rw [← norm_ne_zero_iff, D.norm_ι]
  exact abs_ne_zero.2 h

theorem fr_norm (f g : A) : ‖D.ι x f / D.ι x g‖ = |x.toFun f| / |x.toFun g| := by
  rw [norm_div, D.norm_ι, D.norm_ι]

/-- A fraction with nonzero denominator has a positive denominator after expanding. -/
theorem fr_sq (f g : A) (hg : x.toFun g ≠ 0) : D.ι x (f * g) / D.ι x (g * g) = D.ι x f / D.ι x g := by
  have := ι_ne D x hg
  rw [map_mul, map_mul]
  field_simp

theorem dens (h : D.H x) (ε : ℝ) (hε : 0 < ε) : ∃ f g : A, 0 < x.toFun g ∧ ‖h - D.ι x f / D.ι x g‖ < ε := by
  obtain ⟨⟨f, g⟩, hfg⟩ := (D.dense x).exists_dist_lt h hε
  rw [dist_eq_norm] at hfg
  simp only at hfg
  by_cases hg : x.toFun g = 0
  · have h0 : D.ι x g = 0 := by rw [← norm_eq_zero, D.norm_ι, hg, abs_zero]
    refine ⟨0, 1, by rw [x.map_one]; exact one_pos, ?_⟩
    rw [h0, div_zero] at hfg
    simpa using hfg
  · refine ⟨f * g, g * g, by rw [x.map_mul]; exact mul_self_pos.2 hg, ?_⟩
    rwa [fr_sq D x f g hg]

theorem fr_add (f g f' g' : A) (hg : x.toFun g ≠ 0) (hg' : x.toFun g' ≠ 0) :
    D.ι x f / D.ι x g + D.ι x f' / D.ι x g' = D.ι x (f * g' + f' * g) / D.ι x (g * g') := by
  have := ι_ne D x hg
  have := ι_ne D x hg'
  rw [map_add, map_mul, map_mul, map_mul]
  field_simp

theorem fr_na (f g f' g' : A) (hg : 0 < x.toFun g) (hg' : 0 < x.toFun g') :
    ‖D.ι x f / D.ι x g + D.ι x f' / D.ι x g'‖ ≤ max ‖D.ι x f / D.ι x g‖ ‖D.ι x f' / D.ι x g'‖ := by
  rw [fr_add D x f g f' g' hg.ne' hg'.ne', fr_norm, fr_norm, fr_norm, x.map_mul, abs_mul, abs_of_pos hg,
    abs_of_pos hg', div_le_iff₀ (mul_pos hg hg')]
  refine (x_abs x _ _).trans ?_
  rw [x.map_mul, x.map_mul, abs_mul, abs_mul, abs_of_pos hg, abs_of_pos hg']
  refine max_le ?_ ?_
  · calc |x.toFun f| * x.toFun g' = |x.toFun f| / x.toFun g * (x.toFun g * x.toFun g') := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_pos hg hg').le
  · calc |x.toFun f'| * x.toFun g = |x.toFun f'| / x.toFun g' * (x.toFun g * x.toFun g') := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_pos hg hg').le

theorem na (a b : D.H x) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, g, hg, h1⟩ := dens D x a (ε / 3) (by positivity)
  obtain ⟨f', g', hg', h2⟩ := dens D x b (ε / 3) (by positivity)
  have h3 := fr_na D x f g f' g' hg hg'
  set q := D.ι x f / D.ι x g
  set r := D.ι x f' / D.ι x g'
  have h4 : ‖q‖ ≤ ‖a‖ + ε / 3 := by
    have := norm_sub_norm_le q a
    rw [norm_sub_rev] at this
    linarith
  have h5 : ‖r‖ ≤ ‖b‖ + ε / 3 := by
    have := norm_sub_norm_le r b
    rw [norm_sub_rev] at this
    linarith
  have h6 : ‖a + b‖ ≤ ‖a - q‖ + ‖b - r‖ + ‖q + r‖ := by
    have e : a + b = (a - q) + (b - r) + (q + r) := by ring
    calc ‖a + b‖ = ‖(a - q) + (b - r) + (q + r)‖ := by rw [← e]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have h7 : max ‖q‖ ‖r‖ ≤ max ‖a‖ ‖b‖ + ε / 3 :=
    max_le (h4.trans (add_le_add_left (le_max_left _ _) _)) (h5.trans (add_le_add_left (le_max_right _ _) _))
  linarith

theorem near_norm {a q : D.H x} (h : ‖a - q‖ < ‖a‖) : ‖q‖ = ‖a‖ := by
  apply le_antisymm
  · have := na D x (q - a) a
    rw [sub_add_cancel, norm_sub_rev, max_eq_right h.le] at this
    exact this
  · have := na D x (a - q) q
    rw [sub_add_cancel] at this
    rcases le_max_iff.1 this with h' | h'
    · linarith
    · exact h'

/-- The sum of two positive fractions is a positive fraction, and its norm is at least that of the first one. -/
theorem fr_dom (f g f' g' : A) (hf : 0 < x.toFun f) (hg : 0 < x.toFun g) (hf' : 0 < x.toFun f')
    (hg' : 0 < x.toFun g') : 0 < x.toFun (f * g' + f' * g) ∧
      ‖D.ι x f / D.ι x g‖ ≤ ‖D.ι x f / D.ι x g + D.ι x f' / D.ι x g'‖ := by
  have h1 : 0 < x.toFun (f * g') := by rw [x.map_mul]; exact mul_pos hf hg'
  have h2 : 0 < x.toFun (f' * g) := by rw [x.map_mul]; exact mul_pos hf' hg
  have h3 := x_dom x _ _ h1 h2
  have h4 : 0 < x.toFun (f * g' + f' * g) := h1.trans_le h3
  refine ⟨h4, ?_⟩
  rw [fr_add D x f g f' g' hg.ne' hg'.ne', fr_norm, fr_norm, abs_of_pos hf, abs_of_pos hg, abs_of_pos h4,
    x.map_mul g g', abs_of_pos (mul_pos hg hg'), div_le_div_iff₀ hg (mul_pos hg hg')]
  rw [x.map_mul f g'] at h3
  calc x.toFun f * (x.toFun g * x.toFun g') = (x.toFun f * x.toFun g') * x.toFun g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h3 hg.le

theorem pos_not (h : D.H x) : ¬ (Pos D x h ∧ Pos D x (-h)) := by
  rintro ⟨⟨f, g, hf, hg, h1⟩, f', g', hf', hg', h2⟩
  have h3 := (fr_dom D x f g f' g' hf hg hf' hg').2
  have h4 := near_norm D x h1
  rw [norm_neg] at h2
  set q := D.ι x f / D.ι x g
  set r := D.ι x f' / D.ι x g'
  have h5 := na D x (-(h - q)) (-(-h - r))
  have e : -(h - q) + -(-h - r) = q + r := by ring
  rw [e, norm_neg, norm_neg] at h5
  have := max_lt h1 h2
  linarith

theorem pos_of (h : D.H x) (f g : A) (hfg : 0 < x.toFun f * x.toFun g) (h1 : ‖h - D.ι x f / D.ι x g‖ < ‖h‖) :
    Pos D x h := by
  have hg : x.toFun g ≠ 0 := fun h0 => by rw [h0, mul_zero] at hfg; exact lt_irrefl _ hfg
  exact ⟨f * g, g * g, by rwa [x.map_mul], by rw [x.map_mul]; exact mul_self_pos.2 hg, by rwa [fr_sq D x f g hg]⟩

theorem neg_of (h : D.H x) (f g : A) (hfg : x.toFun f * x.toFun g < 0) (h1 : ‖h - D.ι x f / D.ι x g‖ < ‖h‖) :
    Pos D x (-h) := by
  refine pos_of D x (-h) (-f) g (by rw [x_neg]; linarith) ?_
  have e : -h - D.ι x (-f) / D.ι x g = -(h - D.ι x f / D.ι x g) := by rw [map_neg]; ring
  rwa [e, norm_neg, norm_neg]

theorem fr_ne {h : D.H x} {f g : A} (hg : x.toFun g ≠ 0) (h1 : ‖h - D.ι x f / D.ι x g‖ < ‖h‖) :
    x.toFun f * x.toFun g ≠ 0 := by
  refine mul_ne_zero (fun h0 => ?_) hg
  have : D.ι x f = 0 := by rw [← norm_eq_zero, D.norm_ι, h0, abs_zero]
  rw [this, zero_div, sub_zero] at h1
  exact lt_irrefl _ h1

theorem pos_or (h : D.H x) (hh : h ≠ 0) : Pos D x h ∨ Pos D x (-h) := by
  obtain ⟨f, g, hg, h1⟩ := dens D x h ‖h‖ (norm_pos_iff.2 hh)
  rcases lt_or_gt_of_ne (fr_ne D x hg.ne' h1) with h2 | h2
  · exact Or.inr (neg_of D x h f g h2 h1)
  · exact Or.inl (pos_of D x h f g h2 h1)

theorem pos_mul (a b : D.H x) (ha : Pos D x a) (hb : Pos D x b) : Pos D x (a * b) := by
  obtain ⟨f, g, hf, hg, h1⟩ := ha
  obtain ⟨f', g', hf', hg', h2⟩ := hb
  refine ⟨f * f', g * g', by rw [x.map_mul]; exact mul_pos hf hf', by rw [x.map_mul]; exact mul_pos hg hg', ?_⟩
  have h3 := near_norm D x h2
  have e : D.ι x (f * f') / D.ι x (g * g') = D.ι x f / D.ι x g * (D.ι x f' / D.ι x g') := by
    rw [map_mul, map_mul, mul_div_mul_comm]
  rw [e]
  set q := D.ι x f / D.ι x g
  set r := D.ι x f' / D.ι x g'
  have ha : 0 < ‖a‖ := (norm_nonneg _).trans_lt h1
  have hb : 0 < ‖b‖ := (norm_nonneg _).trans_lt h2
  have e' : a * b - q * r = a * (b - r) + (a - q) * r := by ring
  rw [e', norm_mul]
  refine (na D x _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul]; exact mul_lt_mul_of_pos_left h2 ha
  · rw [norm_mul, h3]; exact mul_lt_mul_of_pos_right h1 hb

theorem pos_add (a b : D.H x) (ha : Pos D x a) (hb : Pos D x b) : Pos D x (a + b) := by
  obtain ⟨f, g, hf, hg, h1⟩ := ha
  obtain ⟨f', g', hf', hg', h2⟩ := hb
  have k1 := near_norm D x h1
  have k2 := near_norm D x h2
  obtain ⟨d1, d2⟩ := fr_dom D x f g f' g' hf hg hf' hg'
  have d3 := (fr_dom D x f' g' f g hf' hg' hf hg).2
  refine ⟨f * g' + f' * g, g * g', d1, by rw [x.map_mul]; exact mul_pos hg hg', ?_⟩
  rw [← fr_add D x f g f' g' hg.ne' hg'.ne']
  rw [add_comm] at d3
  set q := D.ι x f / D.ι x g
  set r := D.ι x f' / D.ι x g'
  have h3 : ‖(a + b) - (q + r)‖ < ‖q + r‖ := by
    have e : (a + b) - (q + r) = (a - q) + (b - r) := by ring
    rw [e]
    refine (na D x _ _).trans_lt (max_lt ?_ ?_)
    · rw [k1] at d2; exact h1.trans_le d2
    · rw [k2] at d3; exact h2.trans_le d3
  have h4 : ‖a + b‖ = ‖q + r‖ := by
    rw [norm_sub_rev] at h3
    exact near_norm D x h3
  rwa [h4]

theorem pos_ι (f : A) : Pos D x (D.ι x f) ↔ 0 < x.toFun f := by
  have key : ∀ f : A, 0 < x.toFun f → Pos D x (D.ι x f) := by
    intro f hf
    refine ⟨f, 1, hf, by rw [x.map_one]; exact one_pos, ?_⟩
    rw [map_one, div_one, sub_self, norm_zero, D.norm_ι]
    exact abs_pos.2 hf.ne'
  refine ⟨fun h => ?_, key f⟩
  rcases lt_trichotomy (x.toFun f) 0 with h0 | h0 | h0
  · refine absurd ⟨h, ?_⟩ (pos_not D x (D.ι x f))
    rw [← map_neg]
    exact key _ (by rw [x_neg]; linarith)
  · obtain ⟨_, _, _, _, h1⟩ := h
    have : ‖D.ι x f‖ = 0 := by rw [D.norm_ι, h0, abs_zero]
    rw [this] at h1
    exact absurd h1 (not_lt.2 (norm_nonneg _))
  · exact h0

end

/-! ### Analytic functions -/

section
variable (D : ValueFields K A vK)

theorem an_ι (W : Set (RealAn K A vK)) (f : A) : IsAnalytic D W fun y => D.ι y.1 f := by
  intro x
  refine ⟨Set.univ, isOpen_univ, trivial, fun ε hε => ⟨f, 1, fun y _ => ?_⟩⟩
  rw [map_one, div_one, sub_self, norm_zero, y.1.map_one]
  exact ⟨one_ne_zero, hε⟩

theorem an_bdd (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) (x : W) :
    ∃ V : Set (RealAn K A vK), IsOpen V ∧ x.1 ∈ V ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ y : W, y.1 ∈ V → ‖s y‖ ≤ C := by
  obtain ⟨V, hV, hxV, h⟩ := hs x
  obtain ⟨f, g, hfg⟩ := h 1 one_pos
  have hg := (hfg x hxV).1
  set c := |x.1.toFun f| / |x.1.toFun g| + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨V ∩ {y | |y.toFun f| < c * |y.toFun g|}, hV.inter (isOpen_lt (ev_cont f).abs
    (continuous_const.mul (ev_cont g).abs)), ⟨hxV, ?_⟩, 1 + c, by positivity, fun y hy => ?_⟩
  · have hg' : 0 < |x.1.toFun g| := abs_pos.2 hg
    change |x.1.toFun f| < c * |x.1.toFun g|
    rw [← div_lt_iff₀ hg', hc]
    linarith
  · obtain ⟨h1, h2⟩ := hfg y hy.1
    have h3 : ‖D.ι y.1 f / D.ι y.1 g‖ ≤ c := by
      rw [fr_norm]
      exact ((div_lt_iff₀ (abs_pos.2 h1)).2 hy.2).le
    have h4 := norm_sub_norm_le (s y) (D.ι y.1 f / D.ι y.1 g)
    linarith

theorem an_add (W : Set (RealAn K A vK)) (s t : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) (ht : IsAnalytic D W t) :
    IsAnalytic D W (s + t) := by
  intro x
  obtain ⟨V, hV, hxV, h⟩ := hs x
  obtain ⟨V', hV', hxV', h'⟩ := ht x
  refine ⟨V ∩ V', hV.inter hV', ⟨hxV, hxV'⟩, fun ε hε => ?_⟩
  obtain ⟨f, g, h1⟩ := h (ε / 2) (by positivity)
  obtain ⟨f', g', h2⟩ := h' (ε / 2) (by positivity)
  refine ⟨f * g' + f' * g, g * g', fun y hy => ?_⟩
  obtain ⟨a1, a2⟩ := h1 y hy.1
  obtain ⟨b1, b2⟩ := h2 y hy.2
  refine ⟨by rw [y.1.map_mul]; exact mul_ne_zero a1 b1, ?_⟩
  rw [← fr_add D y.1 f g f' g' a1 b1, Pi.add_apply, add_sub_add_comm]
  refine (norm_add_le _ _).trans_lt ?_
  linarith

theorem an_mul (W : Set (RealAn K A vK)) (s t : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) (ht : IsAnalytic D W t) :
    IsAnalytic D W (s * t) := by
  intro x
  obtain ⟨V, hV, hxV, h⟩ := hs x
  obtain ⟨V', hV', hxV', h'⟩ := ht x
  obtain ⟨U, hU, hxU, C, hC, hCs⟩ := an_bdd D W s hs x
  obtain ⟨U', hU', hxU', C', hC', hCt⟩ := an_bdd D W t ht x
  refine ⟨(V ∩ V') ∩ (U ∩ U'), (hV.inter hV').inter (hU.inter hU'), ⟨⟨hxV, hxV'⟩, hxU, hxU'⟩, fun ε hε => ?_⟩
  set δ := min 1 (ε / (C + C' + 2)) with hδ
  have hC2 : 0 < C + C' + 2 := by positivity
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (C + C' + 2) ≤ ε := (le_div_iff₀ hC2).1 (min_le_right _ _)
  obtain ⟨f, g, h1⟩ := h δ hδ0
  obtain ⟨f', g', h2⟩ := h' δ hδ0
  refine ⟨f * f', g * g', fun y hy => ?_⟩
  obtain ⟨a1, a2⟩ := h1 y hy.1.1
  obtain ⟨b1, b2⟩ := h2 y hy.1.2
  have cs := hCs y hy.2.1
  have ct := hCt y hy.2.2
  refine ⟨by rw [y.1.map_mul]; exact mul_ne_zero a1 b1, ?_⟩
  rw [map_mul, map_mul, mul_div_mul_comm, Pi.mul_apply]
  set q := D.ι y.1 f / D.ι y.1 g
  set r := D.ι y.1 f' / D.ι y.1 g'
  have hr : ‖r‖ ≤ C' + 1 := by
    have := norm_sub_norm_le r (t y)
    rw [norm_sub_rev] at this
    linarith
  have e : s y * t y - q * r = s y * (t y - r) + (s y - q) * r := by ring
  rw [e]
  have l1 : ‖s y * (t y - r)‖ ≤ C * δ := by
    rw [norm_mul]; exact mul_le_mul cs b2.le (norm_nonneg _) hC
  have l2 : ‖(s y - q) * r‖ ≤ δ * (C' + 1) := by
    rw [norm_mul]; exact mul_le_mul a2.le hr (norm_nonneg _) hδ0.le
  refine (norm_add_le _ _).trans_lt ?_
  nlinarith

theorem an_neg (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) : IsAnalytic D W (-s) := by
  intro x
  obtain ⟨V, hV, hxV, h⟩ := hs x
  refine ⟨V, hV, hxV, fun ε hε => ?_⟩
  obtain ⟨f, g, h1⟩ := h ε hε
  refine ⟨-f, g, fun y hy => ⟨(h1 y hy).1, ?_⟩⟩
  have e : (-s) y - D.ι y.1 (-f) / D.ι y.1 g = -(s y - D.ι y.1 f / D.ι y.1 g) := by
    rw [map_neg, Pi.neg_apply]; ring
  rw [e, norm_neg]
  exact (h1 y hy).2

/-- The ring of analytic functions. -/
def O (W : Set (RealAn K A vK)) : Subring (∀ y : W, D.H y.1) where
  carrier := {s | IsAnalytic D W s}
  mul_mem' {s t} hs ht := an_mul D W s t hs ht
  add_mem' {s t} hs ht := an_add D W s t hs ht
  neg_mem' {s} hs := an_neg D W s hs
  one_mem' := by
    have := an_ι D W 1
    simp only [map_one] at this
    exact this
  zero_mem' := by
    have := an_ι D W 0
    simp only [map_zero] at this
    exact this

theorem an_res (W W' : Set (RealAn K A vK)) (hW : W' ⊆ W) (s : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) :
    IsAnalytic D W' fun y => s ⟨y.1, hW y.2⟩ := by
  intro x
  obtain ⟨V, hV, hxV, h⟩ := hs ⟨x.1, hW x.2⟩
  refine ⟨V, hV, hxV, fun ε hε => ?_⟩
  obtain ⟨f, g, h1⟩ := h ε hε
  exact ⟨f, g, fun y hy => h1 ⟨y.1, hW y.2⟩ hy⟩

theorem an_glue (W : Set (RealAn K A vK)) (J : Type) (V : J → Set (RealAn K A vK)) (hV : ∀ j, IsOpen (V j))
    (hW : W ⊆ ⋃ j, V j) (s : ∀ j, ∀ y : (W ∩ V j : Set (RealAn K A vK)), D.H y.1)
    (hs : ∀ j, IsAnalytic D (W ∩ V j) (s j))
    (hc : ∀ j k y (hj : y ∈ W ∩ V j) (hk : y ∈ W ∩ V k), s j ⟨y, hj⟩ = s k ⟨y, hk⟩) :
    ∃! t : ∀ y : W, D.H y.1, IsAnalytic D W t ∧ ∀ j y (h : y ∈ W ∩ V j), t ⟨y, h.1⟩ = s j ⟨y, h⟩ := by
  have hj : ∀ y : W, ∃ j, y.1 ∈ V j := fun y => Set.mem_iUnion.1 (hW y.2)
  choose j hjV using hj
  have key : ∀ i y (h : y ∈ W ∩ V i), s (j ⟨y, h.1⟩) ⟨y, h.1, hjV ⟨y, h.1⟩⟩ = s i ⟨y, h⟩ :=
    fun i y h => hc _ _ _ _ _
  refine ⟨fun y => s (j y) ⟨y.1, y.2, hjV y⟩, ⟨fun x => ?_, key⟩, fun t ht => ?_⟩
  · obtain ⟨U, hU, hxU, h⟩ := hs (j x) ⟨x.1, x.2, hjV x⟩
    refine ⟨U ∩ V (j x), hU.inter (hV _), ⟨hxU, hjV x⟩, fun ε hε => ?_⟩
    obtain ⟨f, g, h1⟩ := h ε hε
    refine ⟨f, g, fun y hy => ?_⟩
    have h2 := h1 ⟨y.1, y.2, hy.2⟩ hy.1
    have h3 := key (j x) y.1 ⟨y.2, hy.2⟩
    rw [← h3] at h2
    exact h2
  · funext y
    exact ht.2 (j y) y.1 ⟨y.2, hjV y⟩

/-- Near a point where `s` does not vanish, `s` is bounded below and well approximated by a fraction. -/
theorem an_low (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) (x : W) (hx : s x ≠ 0) :
    ∃ V : Set (RealAn K A vK), IsOpen V ∧ x.1 ∈ V ∧ ∃ f g : A, ∀ y : W, y.1 ∈ V →
      y.1.toFun g ≠ 0 ∧ ‖s x‖ / 3 < ‖s y‖ ∧ ‖s y - D.ι y.1 f / D.ι y.1 g‖ < ‖s y‖ := by
  obtain ⟨V, hV, hxV, h⟩ := hs x
  have hc : 0 < ‖s x‖ := norm_pos_iff.2 hx
  set c := ‖s x‖ with hcd
  obtain ⟨f, g, h1⟩ := h (c / 3) (by positivity)
  refine ⟨V ∩ {y | 2 * c / 3 * |y.toFun g| < |y.toFun f|}, hV.inter (isOpen_lt
    (continuous_const.mul (ev_cont g).abs) (ev_cont f).abs), ⟨hxV, ?_⟩, f, g, fun y hy => ?_⟩
  · obtain ⟨a1, a2⟩ := h1 x hxV
    change 2 * c / 3 * |x.1.toFun g| < |x.1.toFun f|
    rw [← lt_div_iff₀ (abs_pos.2 a1), ← fr_norm D]
    have := norm_sub_norm_le (s x) (D.ι x.1 f / D.ι x.1 g)
    linarith
  · obtain ⟨a1, a2⟩ := h1 y hy.1
    have h2 : 2 * c / 3 < ‖D.ι y.1 f / D.ι y.1 g‖ := by
      rw [fr_norm]
      exact (lt_div_iff₀ (abs_pos.2 a1)).2 hy.2
    have h3 := norm_sub_norm_le (D.ι y.1 f / D.ι y.1 g) (s y)
    rw [norm_sub_rev] at h3
    exact ⟨a1, by linarith, by linarith⟩

theorem an_inv (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) (x : W) (hx : s x ≠ 0) :
    ∃ V : Set (RealAn K A vK), IsOpen V ∧ x.1 ∈ V ∧ ∃ t : ∀ y : (W ∩ V : Set (RealAn K A vK)), D.H y.1,
      IsAnalytic D (W ∩ V) t ∧ ∀ y (h : y ∈ W ∩ V), s ⟨y, h.1⟩ * t ⟨y, h⟩ = 1 := by
  obtain ⟨V, hV, hxV, f0, g0, h0⟩ := an_low D W s hs x hx
  have hc : 0 < ‖s x‖ := norm_pos_iff.2 hx
  set c := ‖s x‖ with hcd
  refine ⟨V, hV, hxV, fun y => (s ⟨y.1, y.2.1⟩)⁻¹, fun z => ?_, fun y h => ?_⟩
  · obtain ⟨U, hU, hzU, h⟩ := hs ⟨z.1, z.2.1⟩
    refine ⟨U, hU, hzU, fun ε hε => ?_⟩
    set δ := min (c / 6) (ε * (c / 3 * (c / 6))) with hδ
    have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
    obtain ⟨f, g, h1⟩ := h δ hδ0
    refine ⟨g, f, fun y hy => ?_⟩
    obtain ⟨a1, a2⟩ := h1 ⟨y.1, y.2.1⟩ hy
    obtain ⟨-, b2, -⟩ := h0 ⟨y.1, y.2.1⟩ y.2.2
    set σ := s ⟨y.1, y.2.1⟩ with hσ
    have hq : c / 6 < ‖D.ι y.1 f / D.ι y.1 g‖ := by
      have h3 := norm_sub_norm_le σ (D.ι y.1 f / D.ι y.1 g)
      have h4 : δ ≤ c / 6 := min_le_left _ _
      linarith
    have hf : y.1.toFun f ≠ 0 := by
      intro hf
      rw [fr_norm, hf, abs_zero, zero_div] at hq
      linarith
    refine ⟨hf, ?_⟩
    have hσ0 : σ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hq0 : D.ι y.1 f / D.ι y.1 g ≠ 0 := norm_pos_iff.1 (by linarith)
    have e : σ⁻¹ - D.ι y.1 g / D.ι y.1 f = -((σ - D.ι y.1 f / D.ι y.1 g) / (σ * (D.ι y.1 f / D.ι y.1 g))) := by
      rw [← inv_div (D.ι y.1 f) (D.ι y.1 g)]
      set q := D.ι y.1 f / D.ι y.1 g
      field_simp
      ring
    change ‖σ⁻¹ - D.ι y.1 g / D.ι y.1 f‖ < ε
    rw [e, norm_neg, norm_div, norm_mul]
    have hm : c / 3 * (c / 6) < ‖σ‖ * ‖D.ι y.1 f / D.ι y.1 g‖ :=
      mul_lt_mul'' b2 hq (by positivity) (by positivity)
    have hm0 : 0 < c / 3 * (c / 6) := by positivity
    rw [div_lt_iff₀ (hm0.trans hm)]
    calc ‖σ - D.ι y.1 f / D.ι y.1 g‖ < δ := a2
      _ ≤ ε * (c / 3 * (c / 6)) := min_le_right _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.le hε.le
  · obtain ⟨-, b2, -⟩ := h0 ⟨y, h.1⟩ h.2
    exact mul_inv_cancel₀ (norm_pos_iff.1 (lt_trans (by positivity) b2))

theorem an_pos (W : Set (RealAn K A vK)) (s : ∀ y : W, D.H y.1) (hs : IsAnalytic D W s) :
    ∃ V : Set (RealAn K A vK), IsOpen V ∧ ∀ y : W, Pos D y.1 (s y) ↔ y.1 ∈ V := by
  refine ⟨⋃₀ {V | IsOpen V ∧ ∀ y : W, y.1 ∈ V → Pos D y.1 (s y)}, isOpen_sUnion fun V hV => hV.1, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have hx0 : s x ≠ 0 := by
      obtain ⟨_, _, _, _, h⟩ := hx
      exact norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
    obtain ⟨V, hV, hxV, f, g, h⟩ := an_low D W s hs x hx0
    refine ⟨V ∩ {y | 0 < y.toFun f * y.toFun g}, ⟨hV.inter (isOpen_lt continuous_const
      ((ev_cont f).mul (ev_cont g))), fun y hy => pos_of D y.1 _ f g hy.2 (h y hy.1).2.2⟩, hxV, ?_⟩
    obtain ⟨a1, -, a3⟩ := h x hxV
    rcases lt_or_gt_of_ne (fr_ne D x.1 a1 a3) with h2 | h2
    · exact absurd ⟨hx, neg_of D x.1 _ f g h2 a3⟩ (pos_not D x.1 (s x))
    · exact h2
  · rintro ⟨V, hV, hxV⟩
    exact hV.2 x hxV

end

/-! ### Existence of the value fields -/

section
variable (x : RealAn K A vK)

/-- The support of a signed seminorm. -/
def sp : Ideal A where
  carrier := {f | x.toFun f = 0}
  zero_mem' := x.map_zero
  add_mem' {f g} hf hg := by
    have h := x_abs x f g
    rw [show x.toFun f = 0 from hf, show x.toFun g = 0 from hg, abs_zero, max_self] at h
    exact abs_eq_zero.1 (le_antisymm h (abs_nonneg _))
  smul_mem' c f hf := by
    change x.toFun (c * f) = 0
    rw [x.map_mul, show x.toFun f = 0 from hf, mul_zero]

theorem mem_sp (f : A) : f ∈ sp x ↔ x.toFun f = 0 := Iff.rfl

instance : (sp x).IsPrime where
  ne_top' := by
    rw [Ideal.ne_top_iff_one, mem_sp, x.map_one]
    exact one_ne_zero
  mem_or_mem' {f g} h := by
    rw [mem_sp, x.map_mul] at h
    exact mul_eq_zero.1 h

/-- The residue field at the support. -/
abbrev κ : Type := (sp x).ResidueField

theorem am_zero (f : A) : algebraMap A (κ x) f = 0 ↔ x.toFun f = 0 :=
  Ideal.algebraMap_residueField_eq_zero

theorem frac (q : κ x) : ∃ f g : A, x.toFun g ≠ 0 ∧ q = algebraMap A (κ x) f / algebraMap A (κ x) g := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ sp x) q
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨f, g, fun h => ?_, rfl⟩
  exact nonZeroDivisors.ne_zero hb (Ideal.Quotient.eq_zero_iff_mem.2 h)

theorem x_congr {f g : A} (h : algebraMap A (κ x) f = algebraMap A (κ x) g) : |x.toFun f| = |x.toFun g| := by
  have h1 : x.toFun (f - g) = 0 := by rw [← am_zero, map_sub, h, sub_self]
  have h2 : x.toFun (g - f) = 0 := by rw [← am_zero, map_sub, h, sub_self]
  have a := x_abs x (f - g) g
  have b := x_abs x (g - f) f
  rw [sub_add_cancel, h1, abs_zero, max_eq_right (abs_nonneg _)] at a
  rw [sub_add_cancel, h2, abs_zero, max_eq_right (abs_nonneg _)] at b
  exact le_antisymm a b

/-- The absolute value on the residue field, as a function. -/
noncomputable def nv (q : κ x) : ℝ := |x.toFun (frac x q).choose| / |x.toFun (frac x q).choose_spec.choose|

theorem nv_mk (f g : A) (hg : x.toFun g ≠ 0) :
    nv x (algebraMap A (κ x) f / algebraMap A (κ x) g) = |x.toFun f| / |x.toFun g| := by
  obtain ⟨h1, h2⟩ := (frac x (algebraMap A (κ x) f / algebraMap A (κ x) g)).choose_spec.choose_spec
  unfold nv
  set f' := (frac x (algebraMap A (κ x) f / algebraMap A (κ x) g)).choose
  set g' := (frac x (algebraMap A (κ x) f / algebraMap A (κ x) g)).choose_spec.choose
  have k1 : algebraMap A (κ x) g ≠ 0 := fun h => hg ((am_zero x g).1 h)
  have k2 : algebraMap A (κ x) g' ≠ 0 := fun h => h1 ((am_zero x g').1 h)
  rw [div_eq_div_iff k1 k2, ← map_mul, ← map_mul] at h2
  have h3 := x_congr x h2
  rw [x.map_mul, x.map_mul, abs_mul, abs_mul] at h3
  rw [div_eq_div_iff (abs_ne_zero.2 h1) (abs_ne_zero.2 hg)]
  exact h3.symm

/-- The absolute value on the residue field. -/
noncomputable def av : AbsoluteValue (κ x) ℝ where
  toFun := nv x
  map_mul' p q := by
    obtain ⟨f, g, hg, rfl⟩ := frac x p
    obtain ⟨f', g', hg', rfl⟩ := frac x q
    rw [div_mul_div_comm, ← map_mul, ← map_mul, nv_mk x _ _ hg, nv_mk x _ _ hg',
      nv_mk x _ _ (by rw [x.map_mul]; exact mul_ne_zero hg hg'), x.map_mul, x.map_mul, abs_mul, abs_mul,
      div_mul_div_comm]
  nonneg' q := by
    unfold nv
    positivity
  eq_zero' q := by
    obtain ⟨f, g, hg, rfl⟩ := frac x q
    have k1 : algebraMap A (κ x) g ≠ 0 := fun h => hg ((am_zero x g).1 h)
    rw [nv_mk x _ _ hg, div_eq_zero_iff, div_eq_zero_iff, am_zero, abs_eq_zero, abs_eq_zero, am_zero]
  add_le' p q := by
    obtain ⟨f, g, hg, rfl⟩ := frac x p
    obtain ⟨f', g', hg', rfl⟩ := frac x q
    have k1 : algebraMap A (κ x) g ≠ 0 := fun h => hg ((am_zero x g).1 h)
    have k2 : algebraMap A (κ x) g' ≠ 0 := fun h => hg' ((am_zero x g').1 h)
    have l1 : 0 < |x.toFun g| := abs_pos.2 hg
    have l2 : 0 < |x.toFun g'| := abs_pos.2 hg'
    rw [div_add_div _ _ k1 k2, ← map_mul, ← map_mul, ← map_mul, ← map_add, nv_mk x _ _ hg, nv_mk x _ _ hg',
      nv_mk x _ _ (by rw [x.map_mul]; exact mul_ne_zero hg hg'), div_add_div _ _ l1.ne' l2.ne', x.map_mul g g', abs_mul]
    refine div_le_div_of_nonneg_right ?_ (mul_pos l1 l2).le
    refine (x_abs x _ _).trans ?_
    rw [x.map_mul, x.map_mul, abs_mul, abs_mul]
    exact max_le_add_of_nonneg (by positivity) (by positivity)

theorem av_mk (f g : A) (hg : x.toFun g ≠ 0) :
    av x (algebraMap A (κ x) f / algebraMap A (κ x) g) = |x.toFun f| / |x.toFun g| := nv_mk x f g hg

theorem av_ι (f : A) : av x (algebraMap A (κ x) f) = |x.toFun f| := by
  have := av_mk x f 1 (by rw [x.map_one]; exact one_ne_zero)
  rwa [map_one, div_one, x.map_one, abs_one, div_one] at this

/-- The homomorphism to the completion. -/
noncomputable def io : A →+* (av x).Completion :=
  (UniformSpace.Completion.coeRingHom : WithAbs (av x) →+* (av x).Completion).comp
    ((WithAbs.equiv (av x)).symm.toRingHom.comp (algebraMap A (κ x)))

theorem io_div (f g : A) : io x f / io x g =
    ((WithAbs.toAbs (av x) (algebraMap A (κ x) f / algebraMap A (κ x) g) : WithAbs (av x)) : (av x).Completion) := by
  have : (WithAbs.toAbs (av x) (algebraMap A (κ x) f / algebraMap A (κ x) g) : WithAbs (av x)) =
    WithAbs.toAbs (av x) (algebraMap A (κ x) f) / WithAbs.toAbs (av x) (algebraMap A (κ x) g) := rfl
  rw [this]
  exact (map_div₀ (UniformSpace.Completion.coeRingHom : WithAbs (av x) →+* (av x).Completion) _ _).symm

end

theorem ex (K A : Type) [Field K] [CommRing A] [Algebra K A] (vK : K → ℝ) : Nonempty (ValueFields K A vK) := by
  refine ⟨{ H := fun x => (av x).Completion, inst := fun x => inferInstance, complete := fun x => inferInstance,
            ι := io, norm_ι := fun x f => ?_, dense := fun x => ?_ }⟩
  · change ‖((WithAbs.toAbs (av x) (algebraMap A (κ x) f) : WithAbs (av x)) : (av x).Completion)‖ = _
    rw [UniformSpace.Completion.norm_coe]
    exact av_ι x f
  · refine (UniformSpace.Completion.denseRange_coe (α := WithAbs (av x))).mono ?_
    rintro _ ⟨q, rfl⟩
    obtain ⟨f, g, -, h⟩ := frac x (WithAbs.ofAbs q)
    refine ⟨(f, g), ?_⟩
    change io x f / io x g = _
    rw [io_div, ← h]

end OMA.P363709

open OMA.P363709 in
theorem OMA.solution : type_of% @OMA.S_mo_363709.main := by
  intro K A _ _ _ vK
  refine ⟨ex K A vK, fun D => ⟨fun W => ⟨⟨O D W, fun s => Iff.rfl⟩, an_ι D W⟩, an_res D, an_glue D, an_inv D,
    fun x => ⟨pos_or D x, pos_not D x, fun a b ha hb => ⟨pos_add D x a b ha hb, pos_mul D x a b ha hb⟩, pos_ι D x⟩, an_pos D⟩⟩

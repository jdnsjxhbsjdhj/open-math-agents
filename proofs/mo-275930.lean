import OMAStatements.S_mo_275930
import Mathlib

namespace OMA_Helpers
open GromovHausdorff OMA.S_mo_275930

lemma rdist {A B : Type} [MetricSpace A] [MetricSpace B] (p q : RProd A B) :
    dist p q = √(dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := by
  have := WithLp.prod_dist_eq_add (p := 2) (by norm_num) p q
  refine Eq.trans this ?_
  rw [Real.sqrt_eq_rpow]
  norm_num

lemma redist {A B : Type} [PseudoEMetricSpace A] [PseudoEMetricSpace B] (p q : RProd A B) :
    edist p q = (edist p.fst q.fst ^ 2 + edist p.snd q.snd ^ 2) ^ (1/2 : ℝ) := by
  have := WithLp.prod_edist_eq_add (p := 2) (by norm_num) p q
  refine Eq.trans this ?_
  norm_num

lemma diam_bound (M : Set GHSpace) (hM : IsCompact (closure M)) : ∃ D : ℝ, ∀ (X : Type)
    [MetricSpace X] [CompactSpace X] [Nonempty X], toGHSpace X ∈ M →
      Metric.diam (Set.univ : Set X) ≤ D := by
  obtain ⟨R, hR⟩ := (hM.isBounded.subset subset_closure).subset_closedBall (toGHSpace Unit)
  refine ⟨2 * (|R| + 1), ?_⟩
  intro X _ _ _ hX
  have h1 : ghDist X Unit ≤ R := by
    have := hR hX
    rw [Metric.mem_closedBall] at this
    exact this
  have h2 : Metric.hausdorffDist (Set.range (optimalGHInjl X Unit))
      (Set.range (optimalGHInjr X Unit)) < |R| + 1 := by
    rw [hausdorffDist_optimal]
    linarith [le_abs_self R]
  have fin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (Set.range_nonempty (optimalGHInjl X Unit)) (Set.range_nonempty (optimalGHInjr X Unit))
    (isCompact_range (isometry_optimalGHInjl X Unit).continuous).isBounded
    (isCompact_range (isometry_optimalGHInjr X Unit).continuous).isBounded
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  intro x _ y _
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (Set.mem_range_self x) h2 fin
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (Set.mem_range_self y) h2 fin
  have huv : u = v := rfl
  subst huv
  rw [← (isometry_optimalGHInjl X Unit).dist_eq x y]
  linarith [dist_triangle_right (optimalGHInjl X Unit x) (optimalGHInjl X Unit y)
    (optimalGHInjr X Unit u)]

lemma li_prod {X Y X' Y' : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace X'] [MetricSpace Y']
    (h : LocallyIsometric X Y) (h' : LocallyIsometric X' Y') :
    LocallyIsometric (RProd X X') (RProd Y Y') := by
  intro x
  obtain ⟨r, f, hr, hf, hs⟩ := h x.fst
  obtain ⟨r', f', hr', hf', hs'⟩ := h' x.snd
  have b1 : ∀ {A B : Type} [MetricSpace A] [MetricSpace B] (p q : RProd A B),
      dist p.fst q.fst ≤ dist p q := by
    intro A B _ _ p q
    rw [rdist p q]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist p.snd q.snd)])
  have b2 : ∀ {A B : Type} [MetricSpace A] [MetricSpace B] (p q : RProd A B),
      dist p.snd q.snd ≤ dist p q := by
    intro A B _ _ p q
    rw [rdist p q]
    exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (dist p.fst q.fst)])
  have key : ∀ p q : RProd X X', p.fst ∈ Metric.ball x.fst r → q.fst ∈ Metric.ball x.fst r →
      p.snd ∈ Metric.ball x.snd r' → q.snd ∈ Metric.ball x.snd r' →
      dist (WithLp.toLp 2 (f p.fst, f' p.snd) : RProd Y Y') (WithLp.toLp 2 (f q.fst, f' q.snd))
        = dist p q := by
    intro p q h1 h2 h3 h4
    rw [rdist, rdist p q]
    change √(dist (f p.fst) (f q.fst) ^ 2 + dist (f' p.snd) (f' q.snd) ^ 2) = _
    rw [hf _ h1 _ h2, hf' _ h3 _ h4]
  refine ⟨min r r', fun p => WithLp.toLp 2 (f p.fst, f' p.snd), lt_min hr hr', ?_, ?_⟩
  · intro p hp q hq
    rw [Metric.mem_ball, lt_min_iff] at hp hq
    exact key p q ((b1 _ _).trans_lt hp.1) ((b1 _ _).trans_lt hq.1)
      ((b2 _ _).trans_lt hp.2) ((b2 _ _).trans_lt hq.2)
  · intro y hy
    have hy' := hy
    rw [Metric.mem_ball, lt_min_iff] at hy'
    obtain ⟨p, hp, hpy⟩ := hs (show y.fst ∈ Metric.ball (f x.fst) r from (b1 _ _).trans_lt hy'.1)
    obtain ⟨q, hq, hqy⟩ := hs' (show y.snd ∈ Metric.ball (f' x.snd) r' from (b2 _ _).trans_lt hy'.2)
    have e : (WithLp.toLp 2 (f p, f' q) : RProd Y Y') = y := by rw [hpy, hqy]; rfl
    refine ⟨WithLp.toLp 2 (p, q), ?_, e⟩
    have := key (WithLp.toLp 2 (p, q)) x hp (Metric.mem_ball_self hr) hq (Metric.mem_ball_self hr')
    rw [Metric.mem_ball, ← this]
    change dist (WithLp.toLp 2 (f p, f' q) : RProd Y Y') _ < _
    rw [e]
    exact hy

lemma dist_circ (a : ℝ) (ha : 0 < a) (v w : ℝ) (h : |v - w| ≤ a / 2) :
    dist (v : AddCircle a) (w : AddCircle a) = |v - w| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff a ha.ne').2 (by rwa [abs_of_pos ha])

lemma li_circ (a : ℝ) [Fact (0 < a)] : LocallyIsometric (AddCircle a) ℝ := by
  have ha : 0 < a := Fact.out
  intro x
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ∃ (r : ℝ) (f : AddCircle a → ℝ), 0 < r ∧
    (∀ p ∈ Metric.ball (u : AddCircle a) r, ∀ q ∈ Metric.ball (u : AddCircle a) r,
      dist (f p) (f q) = dist p q) ∧
    Metric.ball (f (u : AddCircle a)) r ⊆ f '' Metric.ball (u : AddCircle a) r
  have hf : ∀ y : ℝ, y ∈ Set.Ico (u - a / 2) (u - a / 2 + a) →
      ((AddCircle.equivIco a (u - a / 2) (y : AddCircle a) : _) : ℝ) = y := by
    intro y hy
    rw [AddCircle.equivIco_coe_eq hy]
  have key : ∀ p ∈ Metric.ball (u : AddCircle a) (a / 4), ∃ v : ℝ, |v - u| < a / 4 ∧
      (v : AddCircle a) = p ∧ ((AddCircle.equivIco a (u - a / 2) p : _) : ℝ) = v := by
    intro p hp
    have h1 := (AddCircle.equivIco a (u - a / 2) p).2
    have h2 : (((AddCircle.equivIco a (u - a / 2) p : _) : ℝ) : AddCircle a) = p :=
      (AddCircle.equivIco a (u - a / 2)).symm_apply_apply p
    refine ⟨_, ?_, h2, rfl⟩
    rw [Metric.mem_ball, ← h2, dist_circ a ha] at hp
    · exact hp
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
  refine ⟨a / 4, fun p => (AddCircle.equivIco a (u - a / 2) p : ℝ), by linarith, ?_, ?_⟩
  · intro p hp q hq
    obtain ⟨v, hv, rfl, hv'⟩ := key p hp
    obtain ⟨w, hw, rfl, hw'⟩ := key q hq
    dsimp only
    rw [hv', hw', dist_circ a ha, Real.dist_eq]
    rw [abs_lt] at hv hw
    rw [abs_le]; constructor <;> linarith [hv.1, hv.2, hw.1, hw.2]
  · intro y hy
    dsimp only at hy
    rw [hf u ⟨by linarith, by linarith⟩, Metric.mem_ball, Real.dist_eq] at hy
    have hy' := abs_lt.1 hy
    refine ⟨(y : AddCircle a), ?_, hf y ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩
    rw [Metric.mem_ball, dist_circ a ha _ _ (by linarith)]
    exact hy

lemma diam_ge (S : Type) [MetricSpace S] [CompactSpace S] [Nonempty S] (a : ℝ) [Fact (0 < a)]
    [Fact (0 < a⁻¹)] : a / 2 ≤ Metric.diam (Set.univ : Set (RProd S (Torus a))) := by
  have ha : 0 < a := Fact.out
  let s : S := Classical.arbitrary S
  let P : ℝ → RProd S (Torus a) := fun v => WithLp.toLp 2 (s, WithLp.toLp 2 ((v : AddCircle a), 0))
  have h := Metric.dist_le_diam_of_mem (isCompact_univ : IsCompact
    (Set.univ : Set (RProd S (Torus a)))).isBounded (Set.mem_univ (P (a/2))) (Set.mem_univ (P 0))
  refine le_trans (le_of_eq ?_) h
  have e : dist ((a / 2 : ℝ) : AddCircle a) ((0 : ℝ) : AddCircle a) = a / 2 := by
    rw [dist_circ a ha] <;> rw [sub_zero, abs_of_pos (by linarith)]
  rw [rdist, rdist (P (a/2)).snd]
  change _ = √(dist s s ^ 2 + √(dist ((a / 2 : ℝ) : AddCircle a) ((0 : ℝ) : AddCircle a) ^ 2
    + dist (0 : AddCircle a⁻¹) 0 ^ 2) ^ 2)
  rw [e, dist_self, dist_self]
  simp [Real.sqrt_sq (by linarith : (0:ℝ) ≤ a / 2), ha.le]

lemma not_hom (t : ℂ) (hr : t.re = 1 / 4) (hi : t.im = 2) : ¬ ∃ c : ℂ, c ≠ 0 ∧
    ∀ z, z ∈ AddSubgroup.closure {1, t} ↔ c * z ∈ conjLattice (AddSubgroup.closure {1, t}) := by
  have m1 : ∀ z, z ∈ AddSubgroup.closure {1, t} → ∃ m n : ℤ, z.re = m + n / 4 ∧ z.im = 2 * n := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hz
    refine ⟨m, n, ?_, ?_⟩ <;> simp [hr, hi] <;> ring
  have m2 : ∀ z, z ∈ conjLattice (AddSubgroup.closure {1, t}) →
      ∃ m n : ℤ, z.re = m + n / 4 ∧ z.im = - (2 * n) := by
    rintro z ⟨w, hw, rfl⟩
    obtain ⟨m, n, h1, h2⟩ := m1 w hw
    exact ⟨m, n, by simpa using h1, by simpa using h2⟩
  have o1 : (1 : ℂ) ∈ AddSubgroup.closure {1, t} := AddSubgroup.subset_closure (by simp)
  have ot : t ∈ AddSubgroup.closure {1, t} := AddSubgroup.subset_closure (by simp)
  have big : ∀ (z : ℂ) (m n : ℤ), z ≠ 0 → z.re = m + n / 4 → z.im ^ 2 = 4 * (n : ℝ) ^ 2 →
      1 ≤ Complex.normSq z ∧ (Complex.normSq z ≤ 1 → n = 0) := by
    intro z m n hz h1 h2
    rw [Complex.normSq_apply]
    by_cases hn : n = 0
    · subst hn
      have hm : m ≠ 0 := by
        rintro rfl
        apply hz
        apply Complex.ext
        · simpa using h1
        · simpa using h2
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
        exact_mod_cast Int.one_le_abs (pow_ne_zero 2 hm) |>.trans_eq (abs_of_nonneg (sq_nonneg m))
      refine ⟨?_, fun _ => rfl⟩
      rw [h1]; push_cast
      nlinarith [sq_nonneg z.im]
    · have : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast Int.one_le_abs (pow_ne_zero 2 hn) |>.trans_eq (abs_of_nonneg (sq_nonneg n))
      exact ⟨by nlinarith [sq_nonneg z.re], fun h => by nlinarith [sq_nonneg z.re]⟩
  rintro ⟨c, hc, h⟩
  have c1 := (h 1).1 o1
  rw [mul_one] at c1
  obtain ⟨m, n, hm, hn⟩ := m2 c c1
  obtain ⟨k1, k2⟩ := big c m n hc hm (by rw [hn]; ring)
  have c2 : c⁻¹ ∈ AddSubgroup.closure {1, t} := by
    rw [h, mul_inv_cancel₀ hc]
    exact ⟨1, o1, by simp⟩
  obtain ⟨m', n', hm', hn'⟩ := m1 _ c2
  obtain ⟨k3, -⟩ := big _ m' n' (inv_ne_zero hc) hm' (by rw [hn']; ring)
  rw [Complex.normSq_inv] at k3
  have k4 : Complex.normSq c ≤ 1 := by
    have := (one_le_inv₀ (Complex.normSq_pos.2 hc)).1 k3
    exact this
  have n0 := k2 k4
  subst n0
  have ci : c.im = 0 := by simpa using hn
  have cr : c.re = m := by simpa using hm
  have cm : m * m = 1 := by
    have : Complex.normSq c = 1 := le_antisymm k4 k1
    rw [Complex.normSq_apply, ci, cr] at this
    have h3 : (m : ℝ) * m = 1 := by linarith
    exact_mod_cast h3
  obtain ⟨p, q, hp, hq⟩ := m2 _ ((h t).1 ot)
  rw [Complex.mul_re, ci, cr, hr, hi] at hp
  rw [Complex.mul_im, ci, cr, hr, hi] at hq
  have e1 : (m : ℝ) = - q := by linarith
  have e2 : (m : ℝ) = 2 * p := by linarith
  have e3 : m = 2 * p := by exact_mod_cast e2
  subst e3
  have : 2 * (2 * (p * p)) = 1 := by linarith
  omega

lemma conj_iso (L : AddSubgroup ℂ) : Nonempty ((ℂ ⧸ L) ≃ᵢ (ℂ ⧸ conjLattice L)) := by
  let e : (ℂ ⧸ L) ≃+ (ℂ ⧸ conjLattice L) :=
    QuotientAddGroup.congr L (conjLattice L) (starRingAut (R := ℂ)).toAddEquiv rfl
  refine ⟨⟨e.toEquiv, ?_⟩⟩
  refine AddMonoidHomClass.isometry_of_norm e ?_
  intro x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖((starRingEnd ℂ z : ℂ) : ℂ ⧸ conjLattice L)‖ = ‖((z : ℂ) : ℂ ⧸ L)‖
  rw [QuotientAddGroup.norm_mk, QuotientAddGroup.norm_mk]
  exact Metric.infDist_image (Φ := starRingEnd ℂ) Complex.isometry_conj

lemma prod_iso (S A B : Type) [MetricSpace S] [PseudoEMetricSpace A] [PseudoEMetricSpace B]
    (e : A ≃ᵢ B) : Nonempty (RProd S A ≃ᵢ RProd S B) := by
  refine ⟨⟨⟨fun p => WithLp.toLp 2 (p.fst, e p.snd), fun p => WithLp.toLp 2 (p.fst, e.symm p.snd),
    ?_, ?_⟩, ?_⟩⟩
  · intro p; simp; rfl
  · intro p; simp; rfl
  · intro p q
    rw [redist, redist p q]
    simp [e.isometry.edist_eq]

end OMA_Helpers

open OMA_Helpers OMA.S_mo_275930 GromovHausdorff in
theorem OMA.solution : type_of% @OMA.S_mo_275930.main := by
  refine ⟨diam_bound, ?_, ?_⟩
  · intro S _ _ _ hS
    refine ⟨?_, ?_⟩
    · intro a _ _
      refine ⟨li_prod hS (li_prod (li_circ a) (li_circ a⁻¹)), ?_⟩
      have ha : 0 < a := Fact.out
      rw [MeasureTheory.Measure.volume_eq_prod, ← Set.univ_prod_univ,
        MeasureTheory.Measure.prod_prod, AddCircle.measure_univ, AddCircle.measure_univ,
        ← ENNReal.ofReal_mul ha.le, mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one]
    · rintro ⟨K, hK, h⟩
      obtain ⟨D, hD⟩ := diam_bound K (by rwa [hK.isClosed.closure_eq])
      have ha : 0 < 2 * |D| + 2 := by positivity
      haveI : Fact (0 < 2 * |D| + 2) := ⟨ha⟩
      haveI : Fact (0 < (2 * |D| + 2)⁻¹) := ⟨inv_pos.2 ha⟩
      have h1 := hD _ (h (2 * |D| + 2))
      have h2 := diam_ge S (2 * |D| + 2)
      linarith [le_abs_self D]
  · refine ⟨⟨1 / 4, 2⟩, by norm_num, _, rfl, not_hom _ rfl rfl, conj_iso _, ?_⟩
    intro S _
    exact prod_iso S _ _ (conj_iso _).some

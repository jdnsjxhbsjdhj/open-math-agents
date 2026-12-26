import OMAStatements.S_mo_395288
import Mathlib

namespace OMA_Helpers
open Filter Topology OMA.S_mo_395288

lemma ulim {X : Type} [TopologicalSpace X] [CompactSpace X] (u : ℕ → X) :
    ∃ x, Tendsto u (hyperfilter ℕ : Filter ℕ) (𝓝 x) := by
  obtain ⟨x, -, hx⟩ := (isCompact_univ (X := X)).ultrafilter_le_nhds
    ((hyperfilter ℕ).map u) (by simp)
  exact ⟨x, hx⟩

lemma hyp_le : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

lemma mid {X : Type} [MetricSpace X] [CompactSpace X] (h : IsLengthMetric X) (p q : X) :
    ∃ m, dist p m ≤ dist p q / 2 ∧ dist m q ≤ dist p q / 2 := by
  choose m hm using fun n : ℕ => h p q (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨x, hx⟩ := ulim m
  have h1 : Tendsto (fun n : ℕ => dist p q / 2 + 1 / ((n : ℝ) + 1))
      (hyperfilter ℕ : Filter ℕ) (𝓝 (dist p q / 2)) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (dist p q / 2)
    rw [add_zero] at this
    exact this.mono_left hyp_le
  exact ⟨x, le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hx) h1 fun n => (hm n).1,
    le_of_tendsto_of_tendsto' (hx.dist tendsto_const_nhds) h1 fun n => (hm n).2⟩

lemma chain {X : Type} [MetricSpace X] [CompactSpace X] (h : IsLengthMetric X) (p q : X) (n : ℕ) :
    ∃ f : ℕ → X, f 0 = p ∧ f (2 ^ n) = q ∧ ∀ i, dist (f i) (f (i + 1)) ≤ dist p q / 2 ^ n := by
  induction n with
  | zero =>
    refine ⟨fun i => if i = 0 then p else q, by simp, by simp, fun i => ?_⟩
    by_cases hi : i = 0 <;> simp [hi]
  | succ n ih =>
    obtain ⟨f, h0, h1, h2⟩ := ih
    choose m hm using mid h
    refine ⟨fun i => if i % 2 = 0 then f (i / 2) else m (f (i / 2)) (f (i / 2 + 1)),
      by simp [h0], ?_, fun i => ?_⟩
    · have : 2 ^ (n + 1) % 2 = 0 := by omega
      have h3 : 2 ^ (n + 1) / 2 = 2 ^ n := by omega
      simp [this, h3, h1]
    · have e : dist p q / 2 ^ (n + 1) = dist p q / 2 ^ n / 2 := by rw [pow_succ]; field_simp
      have h3 := h2 (i / 2)
      have h4 := hm (f (i / 2)) (f (i / 2 + 1))
      rw [e]
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi
      · have a : (i + 1) % 2 = 1 := by omega
        have b : (i + 1) / 2 = i / 2 := by omega
        simp only [hi, a, b, if_true, one_ne_zero, if_false]
        linarith [h4.1]
      · have a : (i + 1) % 2 = 0 := by omega
        have b : (i + 1) / 2 = i / 2 + 1 := by omega
        simp only [hi, a, b, if_true, one_ne_zero, if_false]
        linarith [h4.2]

lemma chain_dist {X : Type} [PseudoMetricSpace X] (f : ℕ → X) (δ : ℝ)
    (h : ∀ i, dist (f i) (f (i + 1)) ≤ δ) (i j : ℕ) :
    dist (f i) (f j) ≤ |(i : ℝ) - j| * δ := by
  have key : ∀ i k : ℕ, dist (f i) (f (i + k)) ≤ k * δ := by
    intro i k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dist_triangle (f i) (f (i + k)) (f (i + k + 1))
      have := h (i + k)
      push_cast
      rw [← add_assoc]
      linarith
  rcases le_total i j with hij | hij
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have := key i k
    simpa using this
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    have := key j k
    rw [dist_comm]
    simpa using this

lemma lip_eq {X : Type} [PseudoMetricSpace X] (c : ℝ → X) (D : ℝ) (hD : D ≤ dist (c 0) (c 1))
    (h : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → dist (c s) (c t) ≤ |s - t| * D)
    (s t : ℝ) (h1 : 0 ≤ s) (h2 : s ≤ 1) (h3 : 0 ≤ t) (h4 : t ≤ 1) :
    dist (c s) (c t) = |s - t| * D := by
  have key : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → dist (c s) (c t) = |s - t| * D := by
    intro s t h1 h2 h3
    refine le_antisymm (h s t h1 (h2.trans h3) (h1.trans h2) h3) ?_
    have a := h 0 s le_rfl zero_le_one h1 (h2.trans h3)
    have b := h t 1 (h1.trans h2) h3 zero_le_one le_rfl
    have c1 := dist_triangle4 (c 0) (c s) (c t) (c 1)
    rw [abs_of_nonpos (by linarith)] at a b ⊢
    linarith
  rcases le_total s t with hst | hst
  · exact key s t h1 hst h4
  · rw [dist_comm, abs_sub_comm]; exact key t s h3 hst h2

lemma geod {X : Type} [MetricSpace X] [CompactSpace X] (h : IsLengthMetric X) (p q : X) :
    ∃ c : unitInterval → X, c 0 = p ∧ c 1 = q ∧ IsMinGeodesic c := by
  choose f h0 h1 h2 using chain h p q
  choose c hc using fun t : ℝ => ulim (fun n => f n ⌊t * 2 ^ n⌋₊)
  have c0 : c 0 = p := tendsto_nhds_unique (hc 0) (by simp [h0])
  have c1 : c 1 = q := by
    refine tendsto_nhds_unique (hc 1) ?_
    have : ∀ n : ℕ, ⌊(1 : ℝ) * 2 ^ n⌋₊ = 2 ^ n := by
      intro n
      rw [one_mul]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ n)
    simp only [this, h1]
    exact tendsto_const_nhds
  have fl : ∀ t : ℝ, 0 ≤ t → Tendsto (fun n : ℕ => (⌊t * 2 ^ n⌋₊ : ℝ) / 2 ^ n)
      (hyperfilter ℕ : Filter ℕ) (𝓝 t) := fun t ht =>
    ((tendsto_nat_floor_mul_div_atTop ht).comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))).mono_left hyp_le
  have L : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
      dist (c s) (c t) ≤ |s - t| * dist p q := by
    intro s t hs _ ht _
    refine le_of_tendsto_of_tendsto' ((hc s).dist (hc t))
      ((((fl s hs).sub (fl t ht)).abs).mul_const (dist p q)) fun n => ?_
    refine (chain_dist (f n) _ (h2 n) _ _).trans (le_of_eq ?_)
    rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ n by positivity)]
    ring
  refine ⟨fun t => c t, by simpa using c0, by simpa using c1, fun s t => ?_⟩
  have := lip_eq c (dist p q) (by rw [c0, c1]) L s t s.2.1 s.2.2 t.2.1 t.2.2
  simpa [c0, c1] using this

lemma hopf_compact (n : ℕ) : CompactSpace (Hopf n) := by
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 2 ∩ {v | 1 ≤ ‖v‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hne : ∀ v : K, (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by
    intro v hv
    have := v.2.2
    simp only [Set.mem_setOf_eq, hv, norm_zero] at this
    linarith
  let g : K → Hopf n := fun v => proj ⟨v, hne v⟩
  have hg : Continuous g :=
    (continuous_quotient_mk' (s := hopfSetoid n)).comp (continuous_subtype_val.subtype_mk hne)
  have hs : Function.Surjective g := by
    intro x
    induction x using Quotient.inductionOn with
    | h v =>
      obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr v.2) (one_lt_two (α := ℝ))
      have hp : (0 : ℝ) < 2 ^ k := by positivity
      have hn : ‖((2 : ℝ) ^ k)⁻¹ • (v : EuclideanSpace ℝ (Fin (n + 1)))‖ = ‖v.1‖ / 2 ^ k := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le]; field_simp
      refine ⟨⟨((2 : ℝ) ^ k)⁻¹ • v.1, ?_, ?_⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, hn, div_le_iff₀ hp]
        rw [zpow_add_one₀ two_ne_zero] at hk2
        linarith
      · rw [Set.mem_setOf_eq, hn, le_div_iff₀ hp]
        linarith
      · refine Quotient.sound (s := hopfSetoid n) ⟨k, ?_⟩
        simp [smul_smul, hp.ne']
  exact hs.compactSpace hg

lemma no_line {n : ℕ} (v : Punct n) (w : Punct n) (hv : v.1 = EuclideanSpace.single 0 1)
    (hw : w.1 = -EuclideanSpace.single 0 1) (c : unitInterval → Hopf n)
    (h0 : c 0 = proj v) (h1 : c 1 = proj w) : ¬ IsLine c := by
  rintro ⟨s, hs, hc, p, d, hl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (s 0).1 = (2 : ℝ) ^ k • v.1 :=
    Quotient.exact (s := hopfSetoid n) (h0.symm.trans (hc 0))
  obtain ⟨l, hl'⟩ : ∃ k : ℤ, (s 1).1 = (2 : ℝ) ^ k • w.1 :=
    Quotient.exact (s := hopfSetoid n) (h1.symm.trans (hc 1))
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hl0 : (0 : ℝ) < 2 ^ l := by positivity
  have hcont : Continuous fun t => (s t).1 0 := by fun_prop
  have e0 : (s 0).1 0 = 2 ^ k := by rw [hk, hv]; simp
  have e1 : (s 1).1 0 = -2 ^ l := by rw [hl', hw]; simp
  obtain ⟨t, ht⟩ : ∃ t, (s t).1 0 = 0 :=
    mem_range_of_exists_le_of_exists_ge hcont ⟨1, by rw [e1]; linarith⟩ ⟨0, by rw [e0]; exact hk0.le⟩
  obtain ⟨a, ha⟩ := hl 0
  obtain ⟨b, hb⟩ := hl 1
  obtain ⟨r, hr⟩ := hl t
  apply (s t).2
  ext i
  by_cases hi : i = 0
  · rw [hi, ht]; simp
  · have f0 : (s 0).1 i = 0 := by rw [hk, hv]; simp [hi]
    have f1 : (s 1).1 i = 0 := by rw [hl', hw]; simp [hi]
    rw [ha] at f0 e0
    rw [hb] at f1 e1
    rw [hr]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at f0 e0 f1 e1 ⊢
    have hab : a - b ≠ 0 := by
      intro h
      have : a = b := by linarith
      subst this
      linarith
    have hd : d i = 0 := by
      have : (a - b) * d i = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left hab
    rw [hd] at f0 ⊢
    linarith

lemma part1 (n : ℕ) : ¬ ∃ d : MetricSpace (Hopf n),
    d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceHopf n ∧
    @IsLengthMetric (Hopf n) d ∧
    ∀ c : unitInterval → Hopf n, @IsMinGeodesic (Hopf n) d c → IsLine c := by
  rintro ⟨d, hd, hlen, hg⟩
  have hc : @CompactSpace (Hopf n) d.toUniformSpace.toTopologicalSpace := by
    rw [hd]; exact hopf_compact n
  have hne : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := by simp
  obtain ⟨c, c0, c1, hcg⟩ := @geod (Hopf n) d hc hlen
    (proj ⟨_, hne⟩) (proj ⟨_, neg_ne_zero.mpr hne⟩)
  exact no_line _ _ rfl rfl c c0 c1 (hg c hcg)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_395288.main := by
  refine ⟨fun n => ⟨hopf_compact n, part1 n⟩, ?_⟩
  intro E _ _ _ L _
  haveI : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcl : IsClosed (L : Set E) := AddSubgroup.isClosed_of_discrete
  have hdist : ∀ x y : E, dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y)
      = Metric.infDist (x - y) (L : Set E) := by
    intro x y
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk]
  have hle : ∀ x y : E, dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y)
      ≤ ‖x - y‖ := by
    intro x y
    rw [hdist]
    simpa using Metric.infDist_le_dist_of_mem (x := x - y) L.zero_mem
  constructor
  · intro p q
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨l, hl, hl2⟩ := hcl.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ (x - y)
    have hq : (QuotientAddGroup.mk (x + (y + l - x)) : E ⧸ L) = QuotientAddGroup.mk y := by
      rw [QuotientAddGroup.eq]
      have : -(x + (y + l - x)) + y = -l := by abel
      rw [this]; exact L.neg_mem hl
    have hD : dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y) = ‖y + l - x‖ := by
      rw [hdist, hl2, dist_eq_norm, ← norm_neg]; congr 1; abel
    refine ⟨x, y + l - x, rfl, hq, fun s t h1 h2 h3 h4 => ?_⟩
    refine lip_eq (fun s : ℝ => (QuotientAddGroup.mk (x + s • (y + l - x)) : E ⧸ L)) _
      ?_ ?_ s t h1 h2 h3 h4
    · simp only [zero_smul, add_zero, one_smul]
      rw [hq]
    · intro s t _ _ _ _
      refine (hle _ _).trans (le_of_eq ?_)
      rw [hD, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  · obtain ⟨e, he, hb⟩ : ∃ e > 0, ∀ l ∈ L, ‖l‖ < e → l = 0 := by
      obtain ⟨e, he, hb⟩ := Metric.isOpen_iff.mp (isOpen_discrete ({0} : Set L)) 0 rfl
      refine ⟨e, he, fun l hl h => ?_⟩
      have : (⟨l, hl⟩ : L) ∈ ({0} : Set L) := hb (by simpa [Metric.mem_ball] using h)
      simpa using this
    refine ⟨e / 2, by positivity, fun x y hxy => le_antisymm (hle x y) ?_⟩
    obtain ⟨l, hl, hl2⟩ := hcl.exists_infDist_eq_dist ⟨0, L.zero_mem⟩ (x - y)
    rw [hdist, hl2, dist_eq_norm]
    by_cases h : ‖l‖ < e
    · rw [hb l hl h, sub_zero]
    · have := norm_sub_norm_le l (x - y)
      rw [norm_sub_rev l (x - y)] at this
      linarith

import OMAStatements.S_wpc_heesch_problem
import Mathlib

-- Credit: @erubboli
namespace OMA.R_wpc_heesch_problem_R2

open OMA.S_wpc_heesch_problem Set Filter Metric Topology

/-- Coarse sampling: after a uniform number of coronas one can cover any
finite sample, allowing a positioning error of one percent of the diameter. -/
def H1 : Prop := ∃ N : ℕ, ∀ S : Set Plane, IsFigure S → ∀ n ≥ N, CanSurround S n →
    ∀ F : Finset Plane, ∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
      ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ diam S / 100

/-- Refinement: after a (possibly different) uniform number of coronas,
a sufficiently accurate finite sample can be repacked with half the error. -/
def H2 : Prop := ∃ N : ℕ, ∀ S : Set Plane, IsFigure S → ∀ n ≥ N, CanSurround S n →
    ∀ (F : Finset Plane) (δ : ℝ), 0 < δ → δ ≤ diam S / 100 →
      (∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
        ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ) →
      ∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
        ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ / 2

lemma bounded_limit {ι : Type} (u : Ultrafilter ι) (f : ι → Plane) (x : Plane) (R : ℝ)
    (h : ∀ᶠ i in (u : Filter ι), dist (f i) x ≤ R) :
    ∃ y, Tendsto f (u : Filter ι) (𝓝 y) := by
  obtain ⟨y, -, hy⟩ := (isCompact_closedBall x R).ultrafilter_le_nhds'
    (Ultrafilter.map f u) (Ultrafilter.mem_map.mpr h)
  exact ⟨y, hy⟩

/-- Placements are written in inverse coordinates: a point belongs to a
copy of S precisely when its coordinate belongs to S. A single convergent
coordinate bounds all the others, including those of the forward maps. -/
lemma limit_placement {ι : Type} (u : Ultrafilter ι) (E : ι → Plane ≃ᵢ Plane)
    (x a : Plane) (ha : Tendsto (fun i => E i x) (u : Filter ι) (𝓝 a)) :
    ∃ e : Plane ≃ᵢ Plane, e x = a ∧ ∀ y, Tendsto (fun i => E i y) (u : Filter ι) (𝓝 (e y)) := by
  have near : ∀ᶠ i in (u : Filter ι), dist (E i x) a < 1 :=
    ha.eventually (ball_mem_nhds a one_pos)
  have point (y : Plane) : ∃ b, Tendsto (fun i => E i y) (u : Filter ι) (𝓝 b) := by
    apply bounded_limit u _ a (dist y x + 1)
    filter_upwards [near] with i hi
    exact (dist_triangle _ (E i x) _).trans (add_le_add (E i |>.dist_eq y x).le hi.le)
  choose f hf using point
  have iso : Isometry f := by
    apply isometry_iff_dist_eq.mpr
    intro y z
    exact tendsto_nhds_unique_of_eventuallyEq ((hf y).dist (hf z)) tendsto_const_nhds
      (Eventually.of_forall fun i => (E i).dist_eq y z)
  have onto : Function.Surjective f := by
    intro b
    obtain ⟨y, hy⟩ := bounded_limit u (fun i => (E i).symm b) x (dist b a + 1) (by
      filter_upwards [near] with i hi
      rw [← (E i).dist_eq, IsometryEquiv.apply_symm_apply]
      exact (dist_triangle _ a _).trans (add_le_add le_rfl (by rw [dist_comm]; exact hi.le)))
    refine ⟨y, tendsto_nhds_unique (hf y) ?_⟩
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply (tendsto_iff_dist_tendsto_zero.mp hy).congr'
    filter_upwards with i
    rw [← (E i).dist_eq ((E i).symm b) y, IsometryEquiv.apply_symm_apply, dist_comm]
  exact ⟨⟨Equiv.ofBijective f ⟨iso.injective, onto⟩, iso⟩, tendsto_nhds_unique (hf x) ha, hf⟩

lemma interior_copy (e : Plane ≃ᵢ Plane) (S : Set Plane) (z : Plane) :
    z ∈ interior (e.symm '' S) ↔ e z ∈ interior S := by
  change z ∈ interior (e.symm.toHomeomorph '' S) ↔ _
  rw [← Homeomorph.image_interior]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change e (e.symm w) ∈ interior S
    simpa using hw
  · intro hz
    exact ⟨e z, hz, e.symm_apply_apply z⟩

/-- Give each sample point an inverse placement. Canonical choices per tile
ensure equality, not just symmetry of S, when two interiors intersect. -/
lemma label_sample {S : Set Plane} (F : Finset Plane) (δ : ℝ)
    (h : ∃ T, IsPacking S T ∧ ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ δ) :
    ∃ (E : Plane → Plane ≃ᵢ Plane) (a : Plane → Plane),
      (∀ x ∈ F, a x ∈ S ∧ dist (a x) (E x x) ≤ δ) ∧
      ∀ x ∈ F, ∀ y ∈ F, ∀ z, E x z ∈ interior S → E y z ∈ interior S → E x = E y := by
  classical
  obtain ⟨T, ⟨copies, sep⟩, cover⟩ := h
  choose! e he using copies
  have hit : ∀ x ∈ F, ∃ U ∈ T, ∃ y ∈ U, dist x y ≤ δ := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := cover x hx
    obtain ⟨U, hu, hyu⟩ := mem_sUnion.mp hy
    exact ⟨U, hu, y, hyu, hxy⟩
  choose! U hU y hy hd using hit
  refine ⟨fun x => (e (U x)).symm, fun x => (e (U x)).symm (y x), ?_, ?_⟩
  · intro x hx
    have hmem : y x ∈ e (U x) '' S := (he _ (hU x hx)).symm ▸ hy x hx
    obtain ⟨w, hw, hw'⟩ := hmem
    constructor
    · change (e (U x)).symm (y x) ∈ S
      rw [← hw', IsometryEquiv.symm_apply_apply]
      exact hw
    · rw [IsometryEquiv.dist_eq, dist_comm]
      exact hd x hx
  · intro x hx v hv z hz hz'
    have mem (b : Plane) (hb : b ∈ F) (h : (e (U b)).symm z ∈ interior S) :
        z ∈ interior (U b) := by
      have m := (interior_copy (e (U b)).symm S z).mpr h
      rwa [IsometryEquiv.symm_symm, he _ (hU b hb)] at m
    by_cases h : U x = U v
    · exact congrArg (fun A => (e A).symm) h
    · exact (Set.disjoint_left.mp (sep (hU x hx) (hU v hv) h) (mem x hx hz) (mem v hv hz')).elim

/-- All finite samples can be approximated arbitrarily well, with no
compatibility between the packings. A common ultrafilter recovers compatible
limits for the placements assigned to every point of the plane. -/
lemma tiles_of_finite_approx {S : Set Plane} (hc : IsCompact S)
    (h : ∀ F : Finset Plane, ∀ ε : ℝ, 0 < ε →
      ∃ T, IsPacking S T ∧ ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ ε) : TilesPlane S := by
  classical
  let I := Finset Plane × ℕ
  let u : Ultrafilter I := Ultrafilter.of atTop
  have hu : (u : Filter I) ≤ atTop := Ultrafilter.of_le _
  have included (x : Plane) : ∀ᶠ i in (u : Filter I), x ∈ i.1 := by
    filter_upwards [(eventually_ge_atTop ((({x} : Finset Plane), 0) : I)).filter_mono hu] with i hi
    exact hi.1 (Finset.mem_singleton_self x)
  let ε : I → ℝ := fun i => 1 / ((i.2 : ℝ) + 1)
  have vanishes : Tendsto ε (u : Filter I) (𝓝 0) := by
    have snd : Tendsto (fun i : I => i.2) (u : Filter I) atTop := by
      apply Filter.tendsto_atTop.2
      intro n
      filter_upwards [(eventually_ge_atTop (((∅ : Finset Plane), n) : I)).filter_mono hu] with i hi
      exact hi.2
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp snd
  choose E a approx consistent using fun i : I =>
    label_sample i.1 (ε i) (h i.1 (ε i) (by unfold ε; positivity))
  have limits (x : Plane) : ∃ e : Plane ≃ᵢ Plane, e x ∈ S ∧
      ∀ z, Tendsto (fun i => E i x z) (u : Filter I) (𝓝 (e z)) := by
    have good := (included x).mono fun i hi => approx i x hi
    obtain ⟨b, hb, hb'⟩ := hc.ultrafilter_le_nhds' (Ultrafilter.map (fun i => a i x) u)
      (Ultrafilter.mem_map.mpr (good.mono fun i hi => hi.1))
    have lim : Tendsto (fun i => E i x x) (u : Filter I) (𝓝 b) := by
      apply tendsto_of_tendsto_of_dist (f₁ := fun i => a i x) hb'
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanishes
        (Eventually.of_forall fun _ => dist_nonneg) (good.mono fun _ hi => hi.2)
    obtain ⟨e, he, he'⟩ := limit_placement u (fun i => E i x) x b lim
    exact ⟨e, he.symm ▸ hb, he'⟩
  choose e he conv using limits
  refine ⟨range (fun x => (e x).symm '' S), ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨(e x).symm, rfl⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
    apply Set.disjoint_left.mpr
    intro z hx hy
    have same : ∀ᶠ i in (u : Filter I), E i x = E i y := by
      filter_upwards [included x, included y,
        (conv x z).eventually (isOpen_interior.mem_nhds ((interior_copy _ _ _).mp hx)),
        (conv y z).eventually (isOpen_interior.mem_nhds ((interior_copy _ _ _).mp hy))]
        with i hi hj hix hiy
      exact consistent i x hi y hj z hix hiy
    have eq : e x = e y := by
      ext w : 1
      refine tendsto_nhds_unique_of_eventuallyEq (conv x w) (conv y w) ?_
      filter_upwards [same] with i hi
      exact congrArg (fun g : Plane ≃ᵢ Plane => g w) hi
    exact hne (congrArg (fun g : Plane ≃ᵢ Plane => g.symm '' S) eq)
  · apply eq_univ_of_forall
    intro x
    exact mem_sUnion.mpr ⟨_, mem_range_self x, e x x, he x, (e x).symm_apply_apply x⟩

theorem main : H1 → H2 → type_of% @OMA.S_wpc_heesch_problem.main := by
  rintro ⟨N, coarse⟩ ⟨M, halve⟩
  refine ⟨max N M, ?_⟩
  intro S hs hnt n hn
  by_contra! big
  apply hnt
  have hc : IsCompact S := by
    obtain ⟨e⟩ := hs
    exact isCompact_iff_compactSpace.mpr e.compactSpace
  apply tiles_of_finite_approx hc
  intro F ε hε
  let D := diam S / 100
  have hd : 0 ≤ D := div_nonneg diam_nonneg (by norm_num)
  have stage (k : ℕ) : ∃ T : Set (Set Plane), T.Finite ∧ IsPacking S T ∧
      ∀ x ∈ F, ∃ y ∈ ⋃₀ T, dist x y ≤ D * (1/2 : ℝ)^k := by
    induction k with
    | zero => simpa using coarse S hs n ((le_max_left N M).trans big.le) hn F
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      rcases hd.eq_or_lt with h | h
      · simpa [← h] using ih
      · apply halve S hs n ((le_max_right N M).trans big.le) hn F _ (by positivity) _ ih
        exact mul_le_of_le_one_right hd (pow_le_one₀ (by norm_num) (by norm_num))
  have lim : Tendsto (fun k : ℕ => D * (1/2 : ℝ)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num)).const_mul D
  obtain ⟨k, hk⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  obtain ⟨T, -, hp, cov⟩ := stage k
  refine ⟨T, hp, fun x hx => ?_⟩
  obtain ⟨y, hy, hxy⟩ := cov x hx
  exact ⟨y, hy, hxy.trans (le_of_lt hk)⟩

end OMA.R_wpc_heesch_problem_R2

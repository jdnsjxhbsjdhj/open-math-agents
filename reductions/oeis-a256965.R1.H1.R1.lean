import OMAReductions.R_oeis_a256965_R1

-- Reduction oeis-a256965.R1.H1.R1 of step oeis-a256965.R1.H1
-- Credit: @MonMothma1ABY

/-!
Finite tests for the unrestricted opaque square. The approximation input
is motivated by Kiderlen, "A lower bound for the length of barriers for
the unit square", §2 (https://hexagonmath.org/pdf/2612.01083v2).
We only ask for approximation of compact sets in a dense set of directions.
The gap input tests finite families with rational endpoints. Neither
hypothesis is proved here. The passage from arbitrary sets, the rounding,
and stability under directional perturbation are proved below.
-/

namespace OMA.R_oeis_a256965_R1_H1_R1

open MeasureTheory
open OMA.S_oeis_a256965
open scoped ENNReal
open Filter Topology

/-- Compact approximation is required only on a dense set of unit normals. -/
def H1 : Prop :=
  ∀ K : Set P, IsCompact K → μH[1] K ≠ ∞ → ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ) (a b : Fin n → P),
      (∑ i, dist (a i) (b i)) ≤ (μH[1] K).toReal + ε ∧
      ∀ v : P, ‖v‖ = 1 → ∀ r : ℝ, 0 < r →
        ∃ w : P, ‖w‖ = 1 ∧ dist w v < r ∧
          volume (((fun x : P => inner ℝ w x) '' K) \
            ⋃ i, Set.uIcc (inner ℝ w (a i)) (inner ℝ w (b i))) ≤ ENNReal.ofReal ε

/-- The gap may depend on the length budget but must be uniform in the number of pieces. -/
def H2 : Prop :=
  ∀ C : ℝ, Real.sqrt 2 < C → C < Real.sqrt 2 + Real.sqrt (3 / 2) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (a b : Fin n → P),
      (∀ i j, ∃ q : ℚ, a i j = (q : ℝ)) → (∀ i j, ∃ q : ℚ, b i j = (q : ℝ)) →
      (∑ i, dist (a i) (b i)) ≤ C →
      ∃ v : P, ‖v‖ = 1 ∧ ENNReal.ofReal δ ≤
        volume (((fun x : P => inner ℝ v x) '' square) \
          ⋃ i, Set.uIcc (inner ℝ v (a i)) (inner ℝ v (b i)))

/-- A compact subset of the measurable hull suffices even for nonmeasurable sets. -/
lemma compactCore (E : Set P) (he : μH[1] E ≠ ∞) (ε : ℝ) (hp : 0 < ε) :
    ∃ K : Set P, IsCompact K ∧ μH[1] K ≤ μH[1] E ∧ μH[1] (E \ K) ≤ ENNReal.ofReal ε := by
  let μ : Measure P := μH[1]
  have hm := measurableSet_toMeasurable μ E
  have heq : μ (toMeasurable μ E) = μ E := by rw [measure_toMeasurable]
  have hfin : μ (toMeasurable μ E) ≠ ∞ := by rw [heq]; exact he
  obtain ⟨K, hsub, hK, hsmall⟩ :=
    hm.exists_isCompact_sdiff_lt hfin (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨K, hK, ?_, ?_⟩
  · exact (measure_mono hsub).trans_eq heq
  · have hs : E \ K ⊆ toMeasurable μ E \ K :=
      fun _ hx => ⟨subset_toMeasurable μ E hx.1, hx.2⟩
    exact (measure_mono hs).trans hsmall.le

lemma fenceProjection (E : Set P) (he : IsFence E) (v : P) (hv : ‖v‖ = 1) :
    (fun x : P => inner ℝ v x) '' square ⊆ (fun x : P => inner ℝ v x) '' E := by
  rintro _ ⟨x, hx, rfl⟩
  let f : Module.Dual ℝ P := (innerSL ℝ v).toLinearMap
  have hf : f ≠ 0 := by
    intro hz
    have h : f v = 0 := by rw [hz]; rfl
    change inner ℝ v v = 0 at h
    rw [real_inner_self_eq_norm_sq, hv] at h
    norm_num at h
  let line := AffineSubspace.mk' x (LinearMap.ker f)
  have dim : Module.finrank ℝ line.direction = 1 := by
    unfold line
    rw [AffineSubspace.direction_mk']
    have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hf
    rw [show Module.finrank ℝ P = 2 from finrank_euclideanSpace_fin] at hd
    omega
  obtain ⟨y, hy, hyE⟩ := he line dim ⟨x, AffineSubspace.self_mem_mk' _ _, hx⟩
  have hk : f (y - x) = 0 := LinearMap.mem_ker.mp (AffineSubspace.mem_mk'.mp hy)
  rw [map_sub, sub_eq_zero] at hk
  exact ⟨y, hyE, hk⟩

lemma projBound (E : Set P) (v : P) (hv : ‖v‖ = 1) :
    volume ((fun x : P => inner ℝ v x) '' E) ≤ μH[1] E := by
  have hl : LipschitzWith 1 (fun x : P => inner ℝ v x) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← inner_sub_right, NNReal.coe_one]
    simpa only [hv] using norm_inner_le_norm (𝕜 := ℝ) v (x - y)
  simpa only [hausdorffMeasure_real, ENNReal.coe_one, ENNReal.one_rpow, one_mul] using
    hl.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num) E

lemma gapInterval (a b c d : ℝ) :
    volume (Set.uIcc a b \ Set.uIcc c d) ≤ ENNReal.ofReal (dist a c + dist b d) := by
  have sub : Set.uIcc a b \ Set.uIcc c d ⊆ Set.uIcc a c ∪ Set.uIcc b d := by
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_uIcc] at hx ⊢
    grind
  calc
    _ ≤ volume (Set.uIcc a c ∪ Set.uIcc b d) := measure_mono sub
    _ ≤ volume (Set.uIcc a c) + volume (Set.uIcc b d) := measure_union_le _ _
    _ = _ := by
      rw [ENNReal.ofReal_add dist_nonneg dist_nonneg, Real.volume_interval,
        Real.volume_interval, dist_comm a c, dist_comm b d, Real.dist_eq, Real.dist_eq]

lemma gapFamily {n : ℕ} (a b c d : Fin n → ℝ) :
    volume ((⋃ i, Set.uIcc (a i) (b i)) \ ⋃ i, Set.uIcc (c i) (d i)) ≤
      ENNReal.ofReal (∑ i, (dist (a i) (c i) + dist (b i) (d i))) := by
  let gap := fun i => Set.uIcc (a i) (b i) \ Set.uIcc (c i) (d i)
  have sub : (⋃ i, Set.uIcc (a i) (b i)) \ (⋃ i, Set.uIcc (c i) (d i)) ⊆ ⋃ i, gap i := by
    rintro x ⟨hx, h⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨i, hi, fun hm => h (Set.mem_iUnion.mpr ⟨i, hm⟩)⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => add_nonneg dist_nonneg dist_nonneg)]
  exact (measure_mono sub).trans ((measure_iUnion_fintype_le volume gap).trans
    (Finset.sum_le_sum fun i _ => gapInterval (a i) (b i) (c i) (d i)))

lemma ratPoint (x : P) (ε : ℝ) (hp : 0 < ε) :
    ∃ y : P, dist x y < ε ∧ ∀ j, ∃ q : ℚ, y j = (q : ℝ) := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  have dense : DenseRange (Pi.map (fun _ : Fin 2 => (Rat.cast : ℚ → ℝ))) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨q, hq⟩ := (e.surjective.denseRange.comp dense e.continuous).exists_dist_lt x hp
  exact ⟨_, hq, fun j => ⟨q j, rfl⟩⟩

lemma roundEnds {n : ℕ} (a b : Fin n → P) (ε : ℝ) (hp : 0 < ε) :
    ∃ a' b' : Fin n → P, (∀ i j, ∃ q : ℚ, a' i j = (q : ℝ)) ∧
      (∀ i j, ∃ q : ℚ, b' i j = (q : ℝ)) ∧
      (∑ i, dist (a' i) (b' i)) ≤ (∑ i, dist (a i) (b i)) + ε ∧
      (∑ i, (dist (a i) (a' i) + dist (b i) (b' i))) ≤ ε := by
  let t : ℝ := ε / (2 * ((n : ℝ)+1))
  have ht : 0 < t := by unfold t; positivity
  choose a' ha ra using fun i => ratPoint (a i) t ht
  choose b' hb rb using fun i => ratPoint (b i) t ht
  have h : (∑ i, (dist (a i) (a' i) + dist (b i) (b' i))) ≤ ε := by
    calc
      _ ≤ ∑ _i : Fin n, (t + t) := Finset.sum_le_sum fun i _ =>
        add_le_add (ha i).le (hb i).le
      _ = n * (t + t) := by simp [mul_add]
      _ ≤ ε := by
        have hε : t * (2 * ((n : ℝ)+1)) = ε := div_mul_cancel₀ _ (by positivity)
        nlinarith
  refine ⟨a', b', ra, rb, ?_, h⟩
  exact (Finset.sum_le_sum (fun i _ => dist_triangle4_left (a i) (b i) (a' i) (b' i))).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl h)

lemma squareConnected : IsCompact square ∧ IsPreconnected square := by
  let e := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm
  have eq : square = e '' Set.Icc (0 : Fin 2 → ℝ) (fun _ => 1) := by
    ext x
    constructor
    · intro h
      exact ⟨x.ofLp, ⟨fun i => (h i).1, fun i => (h i).2⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ i
      exact ⟨hx.1 i, hx.2 i⟩
  rw [eq]
  exact ⟨isCompact_Icc.image e.continuous,
    (convex_Icc (𝕜 := ℝ) _ _).isPreconnected.image e e.continuous.continuousOn⟩

lemma betweenProj (v x y : P) (hx : x ∈ square) (hy : y ∈ square) :
    Set.uIcc (inner ℝ v x) (inner ℝ v y) ⊆ (fun z : P => inner ℝ v z) '' square := by
  have hc : ContinuousOn (fun z : P => inner ℝ v z) square := by fun_prop
  rcases le_total (inner ℝ v x) (inner ℝ v y) with h | h
  · rw [Set.uIcc_of_le h]
    exact squareConnected.2.intermediate_value hx hy hc
  · rw [Set.uIcc_comm, Set.uIcc_of_le h]
    exact squareConnected.2.intermediate_value hy hx hc

lemma corners (v : P) :
    ∃ x ∈ square, ∃ y ∈ square, (fun z : P => inner ℝ v z) '' square =
      Set.uIcc (inner ℝ v x) (inner ℝ v y) := by
  have ne : square.Nonempty := ⟨0, fun i => by simp⟩
  have hc : ContinuousOn (fun z : P => inner ℝ v z) square := by fun_prop
  obtain ⟨x,hx,mn⟩ := squareConnected.1.exists_isMinOn ne hc
  obtain ⟨y,hy,mx⟩ := squareConnected.1.exists_isMaxOn ne hc
  refine ⟨x,hx,y,hy,Set.Subset.antisymm ?_ (betweenProj v x y hx hy)⟩
  rw [Set.uIcc_of_le (mn hy)]
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨mn hz, mx hz⟩

lemma gapChain (A B C : Set ℝ) :
    volume (A \ C) ≤ volume (A \ B) + volume (B \ C) := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inr ⟨h, hx.2⟩
    · exact Or.inl ⟨hx.1, h⟩
  exact (measure_mono sub).trans (measure_union_le _ _)

lemma coreProjection (E K : Set P) (hf : IsFence E) (v : P) (hv : ‖v‖ = 1) :
    volume (((fun z : P => inner ℝ v z) '' square) \
      ((fun z : P => inner ℝ v z) '' K)) ≤ μH[1] (E \ K) := by
  refine le_trans (measure_mono ?_) (projBound (E \ K) v hv)
  rintro t ⟨ht, hn⟩
  obtain ⟨x, hx, hxt⟩ := fenceProjection E hf v hv ht
  exact ⟨x, ⟨hx, fun hk => hn ⟨x, hk, hxt⟩⟩, hxt⟩

lemma squareMotion (v : P) (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ w in 𝓝 v, volume (((fun z : P => inner ℝ v z) '' square) \
      ((fun z : P => inner ℝ w z) '' square)) ≤ ENNReal.ofReal ε := by
  obtain ⟨x,hx,y,hy,eq⟩ := corners v
  let D := fun w : P =>
    dist (inner ℝ v x) (inner ℝ w x) + dist (inner ℝ v y) (inner ℝ w y)
  have dc : ContinuousAt D v := by unfold D; fun_prop
  have sm : D v < ε := by simpa [D] using hp
  filter_upwards [dc.eventually_lt continuousAt_const sm] with w hw
  rw [eq]
  refine le_trans (measure_mono (Set.sdiff_subset_sdiff_right (betweenProj w x y hx hy))) ?_
  exact (gapInterval _ _ _ _).trans (ENNReal.ofReal_le_ofReal hw.le)

lemma familyMotion {n : ℕ} (a b a' b' : Fin n → P) (ε : ℝ) (hp : 0 < ε)
    (h : (∑ i, (dist (a i) (a' i) + dist (b i) (b' i))) ≤ ε) (v : P) (hv : ‖v‖ = 1) :
    ∀ᶠ w in 𝓝 v,
      volume ((⋃ i, Set.uIcc (inner ℝ w (a i)) (inner ℝ w (b i))) \
        ⋃ i, Set.uIcc (inner ℝ v (a' i)) (inner ℝ v (b' i))) ≤ ENNReal.ofReal (ε+ε) := by
  let D := fun w : P => ∑ i, (dist (inner ℝ w (a i)) (inner ℝ v (a' i)) +
    dist (inner ℝ w (b i)) (inner ℝ v (b' i)))
  have dl (x y : P) : dist (inner ℝ v x) (inner ℝ v y) ≤ dist x y := by
    rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
    simpa only [hv, one_mul] using abs_real_inner_le_norm v (x-y)
  have ds : D v ≤ ε := (Finset.sum_le_sum (fun i _ =>
    add_le_add (dl (a i) (a' i)) (dl (b i) (b' i)))).trans h
  have dc : ContinuousAt D v := by unfold D; fun_prop
  have sm : D v < ε+ε := by linarith
  filter_upwards [dc.eventually_lt continuousAt_const sm] with w hw
  exact (gapFamily (fun i => inner ℝ w (a i)) (fun i => inner ℝ w (b i))
    (fun i => inner ℝ v (a' i)) (fun i => inner ℝ v (b' i))).trans
    (ENNReal.ofReal_le_ofReal hw.le)

/-- Unconditional diagonal bound for arbitrary fences, including nonmeasurable ones. -/
lemma diagonalLower (E : Set P) (hf : IsFence E) :
    ENNReal.ofReal (Real.sqrt 2) ≤ μH[1] E := by
  let y : P := WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ))
  have hy : y ∈ square := fun _ => ⟨zero_le_one, le_rfl⟩
  have h0 : (0:P) ∈ square := fun _ => by simp
  have ny : ‖y‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    norm_num [y]
  have pos : 0 < ‖y‖ := by rw [ny]; positivity
  let v := ‖y‖⁻¹ • y
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr pos),
      inv_mul_cancel₀ pos.ne']
  have dot : inner ℝ v y = Real.sqrt 2 := by
    unfold v
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ pos.ne', one_mul, ny]
  have le := (measure_mono ((betweenProj v 0 y h0 hy).trans
    (fenceProjection E hf v hv))).trans (projBound E v hv)
  rw [inner_zero_right, dot, Set.uIcc_of_le (Real.sqrt_nonneg _),
    Real.volume_Icc, sub_zero] at le
  exact le

lemma chainLoss (A B C D F : Set ℝ) (ε : ℝ) (hp : 0 < ε)
    (h₁ : volume (A \ B) ≤ ENNReal.ofReal ε)
    (h₂ : volume (B \ C) ≤ ENNReal.ofReal ε)
    (h₃ : volume (C \ D) ≤ ENNReal.ofReal ε)
    (h₄ : volume (D \ F) ≤ ENNReal.ofReal (ε+ε)) :
    volume (A \ F) ≤ ENNReal.ofReal (5*ε) := by
  have h := (gapChain A B F).trans (add_le_add h₁
    ((gapChain B C F).trans (add_le_add h₂ ((gapChain C D F).trans (add_le_add h₃ h₄)))))
  rwa [← ENNReal.ofReal_add hp.le (by positivity),
    ← ENNReal.ofReal_add hp.le (by positivity),
    ← ENNReal.ofReal_add hp.le (by positivity),
    show ε+(ε+(ε+(ε+ε))) = 5*ε by ring] at h

theorem main : H1 → H2 → OMA.R_oeis_a256965_R1.H1 := by
  intro approx gap E fence
  let L := (μH[1] E).toReal
  let T := Real.sqrt 2 + Real.sqrt (3 / 2)
  change ENNReal.ofReal T ≤ μH[1] E
  by_contra! shorter
  have ef : μH[1] E ≠ ∞ := ne_of_lt (shorter.trans ENNReal.ofReal_lt_top)
  have small : L < T := by
    by_contra! h
    have t := ENNReal.ofReal_le_ofReal h
    unfold L at t
    rw [ENNReal.ofReal_toReal ef] at t
    exact shorter.not_ge t
  obtain ⟨C,lc,ct⟩ := exists_between small
  have floorL := ENNReal.toReal_mono ef (diagonalLower E fence)
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at floorL
  obtain ⟨δ,dp,obstruct⟩ := gap C (floorL.trans_lt lc) ct
  let ε := min ((C-L)/3) (δ/6)
  have hp : 0 < ε := lt_min (by linarith) (by linarith)
  have budget : L + ε + ε ≤ C := by
    have h : ε ≤ (C-L)/3 := min_le_left _ _
    linarith
  have strict : 5*ε < δ := by
    have h : ε ≤ δ/6 := min_le_right _ _
    linarith
  obtain ⟨K, kcomp, kl, loss⟩ := compactCore E ef ε hp
  have kf : μH[1] K ≠ ∞ := ne_of_lt (lt_of_le_of_lt kl (lt_top_iff_ne_top.mpr ef))
  obtain ⟨n,a,b,cost,near⟩ := approx K kcomp kf ε hp
  obtain ⟨a',b',ra,rb,extra,move⟩ := roundEnds a b ε hp
  have total : (∑ i, dist (a' i) (b' i)) ≤ C :=
    extra.trans ((add_le_add (cost.trans
      (add_le_add (ENNReal.toReal_mono ef kl) le_rfl)) le_rfl).trans budget)
  obtain ⟨v,hv,miss⟩ := obstruct n a' b' ra rb total
  obtain ⟨r,rp,good⟩ := Metric.eventually_nhds_iff.mp
    ((squareMotion v ε hp).and (familyMotion a b a' b' ε hp move v hv))
  obtain ⟨w,hw,close,fit⟩ := near v hv r rp
  obtain ⟨sq,ends⟩ := good close
  have h := miss.trans (chainLoss _ _ _ _ _ ε hp sq
    ((coreProjection E K fence w hw).trans loss) fit ends)
  have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal dp.le, ENNReal.toReal_ofReal (by positivity)] at hr
  exact strict.not_ge hr

end OMA.R_oeis_a256965_R1_H1_R1


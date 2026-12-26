import OMAReductions.R_oeis_a256965_R1

-- Reduction oeis-a256965.R1.H1.R2 of step oeis-a256965.R1.H1
-- Credit: @kumagi

namespace OMA.R_oeis_a256965_R1_H1_R2

open MeasureTheory
open OMA.S_oeis_a256965
open scoped ENNReal

/-!
Use increasing compact pieces, not a uniform gap for all sets of a given
length. In particular the missed direction and the positive deficit can
depend on the whole exhaustion. No rectifiability assumption is used.
-/
/-- Interior problem. There is a persistent projection gap for each
nested family inside the square obeying all directional strip budgets. -/
def H1 : Prop :=
  ∀ B : ℝ≥0∞, B < ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3 / 2)) →
    ∀ K : ℕ → Set P, Monotone K → (∀ n, IsCompact (K n)) → (∀ n, K n ⊆ square) →
    (∀ n, μH[1] (K n) ≤ B) →
    (∀ (n : ℕ) (v : P), ‖v‖ = 1 → ∀ U : Set ℝ, MeasurableSet U →
      U ⊆ (fun x : P => inner ℝ v x) '' square →
      volume U + μH[1] (K n \ (fun x : P => inner ℝ v x) ⁻¹' U) ≤ B) →
    ∃ v : P, ‖v‖ = 1 ∧ ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ n,
      δ ≤ volume (((fun x : P => inner ℝ v x) '' square) \
        (fun x : P => inner ℝ v x) '' K n)

/-- Exterior problem. With a fixed interior gap and at least half its
width spent outside, some gap survives, possibly in a different direction. -/
def H2 : Prop :=
  ∀ B : ℝ≥0∞, B < ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3 / 2)) →
    ∀ K : ℕ → Set P, Monotone K → (∀ n, IsCompact (K n)) →
    (∀ n, μH[1] (K n) ≤ B) →
    (∀ (n : ℕ) (v : P), ‖v‖ = 1 → ∀ U : Set ℝ, MeasurableSet U →
      U ⊆ (fun x : P => inner ℝ v x) '' square →
      volume U + μH[1] (K n \ (fun x : P => inner ℝ v x) ⁻¹' U) ≤ B) →
    ∀ w : P, ‖w‖ = 1 → ∀ δ : ℝ≥0∞, 0 < δ →
    (∀ n, δ ≤ volume (((fun x : P => inner ℝ w x) '' square) \
      (fun x : P => inner ℝ w x) '' (K n ∩ square))) →
    (∀ n, δ / 2 ≤ μH[1] (K n \ square)) →
    ∃ v : P, ‖v‖ = 1 ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧ ∀ n,
      ε ≤ volume (((fun x : P => inner ℝ v x) '' square) \
        (fun x : P => inner ℝ v x) '' K n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a256965.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @MonMothma1ABY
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


/-- A projected interval charges only its own strip, even for nonmeasurable fences. -/
lemma stripCost (E : Set P) (he : IsFence E) (v : P) (hv : ‖v‖ = 1)
    (U : Set ℝ) (hu : MeasurableSet U)
    (hs : U ⊆ (fun x : P => inner ℝ v x) '' square) :
    volume U + μH[1] (E \ (fun x : P => inner ℝ v x) ⁻¹' U) ≤ μH[1] E := by
  let p := fun x : P => inner ℝ v x
  have sub : U ⊆ p '' (E ∩ p ⁻¹' U) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := fenceProjection E he v hv (hs ht)
    exact ⟨x, ⟨hx, ht⟩, rfl⟩
  have hp : Continuous p := by unfold p; fun_prop
  exact (add_le_add_left ((measure_mono sub).trans (projBound _ v hv)) _).trans_eq
    (measure_inter_add_sdiff E (hu.preimage hp.measurable))

-- The unit vector calculation follows diagonalLower in the same source.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a256965.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @MonMothma1ABY
/-- A fence carrying two units of length on the lower side of the central
antidiagonal (for instance on the bottom and left edges) clears the conjectured
threshold. The rest of the fence can be anywhere in the plane. -/
lemma heavyHalf (E : Set P) (hf : IsFence E)
    (heavy : 2 ≤ μH[1] (E ∩ {x : P | x 0 + x 1 ≤ 1})) :
    ENNReal.ofReal (Real.sqrt 2 + Real.sqrt (3 / 2)) ≤ μH[1] E := by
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
  let U := Set.Ioc (Real.sqrt 2 / 2) (Real.sqrt 2)
  have hu : U ⊆ (fun x : P => inner ℝ v x) '' square := by
    refine Set.Subset.trans ?_ (betweenProj v 0 y h0 hy)
    rw [inner_zero_right, dot, Set.uIcc_of_le (Real.sqrt_nonneg _)]
    exact fun _ hx => ⟨le_trans (by positivity : 0 ≤ Real.sqrt 2 / 2) hx.1.le, hx.2⟩
  have sub : E ∩ {x : P | x 0 + x 1 ≤ 1} ⊆ E \ (fun x : P => inner ℝ v x) ⁻¹' U := by
    rintro x ⟨hx, hsum⟩
    refine ⟨hx, fun h => ?_⟩
    have gt : Real.sqrt 2 / 2 < inner ℝ v x := h.1
    have eq : inner ℝ y x = x 0 + x 1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, y]
    unfold v at gt
    rw [real_inner_smul_left, eq, inv_mul_eq_div, lt_div_iff₀ pos, ny] at gt
    change x 0 + x 1 ≤ 1 at hsum
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs := stripCost E hf v hv U measurableSet_Ioc hu
  unfold U at hs
  rw [Real.volume_Ioc] at hs
  refine le_trans ?_ ((add_le_add le_rfl (heavy.trans (measure_mono sub))).trans hs)
  rw [← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_add (by linarith [Real.sqrt_nonneg 2]) (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have a : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have b : Real.sqrt (3/2) ≤ 5/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
  linarith

/-- An omitted part of a fence controls all directional gaps simultaneously. -/
lemma gapCost (E K : Set P) (hf : IsFence E) (v : P) (hv : ‖v‖ = 1) :
    volume (((fun x : P => inner ℝ v x) '' square) \
      (fun x : P => inner ℝ v x) '' K) ≤ μH[1] (E \ K) := by
  refine le_trans (measure_mono ?_) (projBound _ v hv)
  rintro t ⟨ht, hn⟩
  obtain ⟨x, hx, rfl⟩ := fenceProjection E hf v hv ht
  exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩

lemma exhaustion (E : Set P) (hm : MeasurableSet E) (hf : μH[1] E ≠ ∞) :
    ∃ K : ℕ → Set P, Monotone K ∧ (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ E) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, μH[1] (E \ K n) < ε := by
  choose A sub c small using fun n : ℕ =>
    hm.exists_isCompact_sdiff_lt hf (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n))
  let K := fun n : ℕ => ⋃ i ∈ Set.Iic n, A i
  refine ⟨K, ?_, fun n => (Set.finite_Iic n).isCompact_biUnion (fun i _ => c i),
    fun n => Set.iUnion_subset fun i => Set.iUnion_subset fun _ => sub i, ?_⟩
  · intro m n h
    exact Set.biUnion_subset_biUnion_left (Set.Iic_subset_Iic.mpr h)
  · intro ε he
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt he.ne'
    have inc : A n ⊆ K n := Set.subset_biUnion_of_mem (Set.mem_Iic.mpr le_rfl)
    exact ⟨n, lt_of_le_of_lt (measure_mono (Set.sdiff_subset_sdiff (Set.Subset.rfl) inc))
      ((small n).trans hn)⟩

theorem main : H1 → H2 → OMA.R_oeis_a256965_R1.H1 := by
  intro inside outside F hF
  by_contra! short
  let E := toMeasurable (μH[1]) F
  let B := μH[1] F
  have meas : MeasurableSet E := measurableSet_toMeasurable _ _
  have eq : μH[1] E = B := measure_toMeasurable F
  have hf : IsFence E := by
    intro L hd hit
    obtain ⟨x, hx, hxF⟩ := hF L hd hit
    exact ⟨x, hx, subset_toMeasurable (μH[1]) F hxF⟩
  have fin : μH[1] E ≠ ∞ := by rw [eq]; exact (short.trans ENNReal.ofReal_lt_top).ne
  obtain ⟨K, mono, comp, sub, small⟩ := exhaustion E meas fin
  have budget (S : Set P) (h : S ⊆ E) (v : P) (hv : ‖v‖ = 1)
      (U : Set ℝ) (hu : MeasurableSet U)
      (hs : U ⊆ (fun x : P => inner ℝ v x) '' square) :
      volume U + μH[1] (S \ (fun x : P => inner ℝ v x) ⁻¹' U) ≤ B :=
    (add_le_add le_rfl (measure_mono (Set.sdiff_subset_sdiff h Set.Subset.rfl))).trans
      ((stripCost E hf v hv U hu hs).trans_eq eq)
  have inc (n : ℕ) : K n ∩ square ⊆ E := Set.inter_subset_left.trans (sub n)
  obtain ⟨w, hw, δ, hd, gap⟩ := inside B short (fun n => K n ∩ square)
    (fun _ _ h => Set.inter_subset_inter (mono h) Set.Subset.rfl)
    (fun n => (comp n).inter squareConnected.1) (fun _ => Set.inter_subset_right)
    (fun n => (measure_mono (inc n)).trans_eq eq) (fun n => budget _ (inc n))
  have half : 0 < δ / 2 := ENNReal.half_pos hd.ne'
  obtain ⟨m, hm⟩ := small _ half
  have spent : δ / 2 ≤ μH[1] (K m \ square) := by
    have cover : E \ (K m ∩ square) ⊆ (E \ K m) ∪ (K m \ square) := by
      intro x hx
      by_cases h : x ∈ K m
      · exact Or.inr ⟨h, fun hs => hx.2 ⟨h, hs⟩⟩
      · exact Or.inl ⟨hx.1, h⟩
    have bound := (gap m).trans ((gapCost E _ hf w hw).trans
      ((measure_mono cover).trans (measure_union_le _ _)))
    by_contra! lt
    exact bound.not_gt ((ENNReal.add_lt_add hm lt).trans_eq (ENNReal.add_halves δ))
  obtain ⟨v, hv, ε, he, residual⟩ := outside B short (fun n => K (m + n))
    (fun _ _ h => mono (Nat.add_le_add_left h m)) (fun n => comp _)
    (fun n => (measure_mono (sub _)).trans_eq eq) (fun n => budget _ (sub _))
    w hw δ hd (fun n => gap _) (fun n => spent.trans
      (measure_mono (Set.sdiff_subset_sdiff (mono (Nat.le_add_right m n)) Set.Subset.rfl)))
  obtain ⟨n, hn⟩ := small ε he
  exact hn.not_ge ((residual n).trans ((gapCost E _ hf v hv).trans
    (measure_mono (Set.sdiff_subset_sdiff Set.Subset.rfl (mono (Nat.le_add_left n m))))))


end OMA.R_oeis_a256965_R1_H1_R2

import OMAReductions.R_mo_283568_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H2` (Global rigidity / uniqueness of intrinsic shape operators).

We decompose `OMA.R_mo_283568_R1.H2` into three classical theorems of global surface theory:
- `H1`: Bonnet's Fundamental Theorem of Surface Theory on simply connected `S²` — every
  `IsIntrinsicShapeOperator B` is realized by a `C³` isometric immersion `F_B : (S², g) → ℝ³`
  with `C²` unit normal `N_B` satisfying `dN_B = dF_B ∘ B`.
- `H2`: Sacksteder / Chern-Lashof global convexity — any `C³` isometric immersion `(F_B, N_B)`
  realizing `IsIntrinsicShapeOperator B` on a smooth convex surface metric embeds `S²` onto
  the frontier of a compact convex body `K_B ⊂ ℝ³` with nonempty interior.
- `H3`: Pogorelov's global rigidity theorem — any `C³` convex isometric embedding `F' : S² → ∂K'`
  of the same Riemannian metric as a smooth convex embedding `F : S² → ∂K` is congruent to `F`
  by an ambient Euclidean rigid motion `x ↦ R x + v` (`R ∈ O(3)`).

Inside this reduction file we prove unconditionally:
1. Every compact convex body `K ⊂ ℝ³` equals `convexHull ℝ (frontier K)`, so congruent frontiers
   determine congruent convex bodies (`K₂ = R(K₁) + v`).
2. For any `C³` convex embedding `F_B : S² → ∂K_B` with `C²` unit normal `N_B` and positive
   semidefinite shape operator `B`, `N_B` is necessarily the outward unit normal of `K_B`
   (via Hahn-Banach supporting hyperplanes, connectedness of `S²`, and the second-derivative
   maximum-radius test).
3. Any two congruent `C³` convex embeddings (`F₂ = R ∘ F₁ + v` with `R ∈ O(3)`, allowing both
   rotations and reflections) have `N₂ = R ∘ N₁` and therefore identical shape operators `B₂ = B₁`.
-/

namespace OMA.R_mo_283568_R1_H2_R1

open OMA.S_mo_283568 OMA.R_mo_283568_R1 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1 (Bonnet's Existence Theorem on `S²`): every intrinsic Gauss-Codazzi shape operator
`B` on a smooth Riemannian 2-sphere is realized by a `C³` isometric immersion `F_B : S² → ℝ³`
with `C²` unit normal `N_B` satisfying the Weingarten equation `dN_B = dF_B ∘ B`. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∃ F_B N_B : S2 → E3,
      ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F_B ∧
      ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N_B ∧
      (∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) =
          inner ℝ u v) ∧
      (∀ p : S2, ‖N_B p‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 2) p,
          inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0) ∧
      (∀ (p : S2) (v : TangentSpace (𝓡 2) p),
        mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))

/-- Pillar 2 (Sacksteder / Chern-Lashof Convexity Theorem): every `C³` isometric immersion
realizing a positive-semidefinite Gauss-Codazzi shape operator `B` on a smooth convex surface
metric embeds `S²` onto the boundary of a compact convex body with nonempty interior. -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K : Set E3) (F : S2 → E3),
    IsSmoothConvexEmbedding K F →
    ∀ (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
      (F_B N_B : S2 → E3),
      IsIntrinsicShapeOperator B →
      ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F_B →
      ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N_B →
      (∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) =
          inner ℝ u v) →
      (∀ p : S2, ‖N_B p‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 2) p,
          inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0) →
      (∀ (p : S2) (v : TangentSpace (𝓡 2) p),
        mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v)) →
      ∃ K_B : Set E3,
        IsCompact K_B ∧ Convex ℝ K_B ∧ (interior K_B).Nonempty ∧
        Function.Injective F_B ∧ Set.range F_B = frontier K_B

/-- Pillar 3 (Pogorelov's Rigidity Theorem): any `C³` convex isometric embedding `F' : S² → ∂K'`
of the same Riemannian metric as a smooth convex embedding `F : S² → ∂K` is congruent to `F`
by an ambient Euclidean rigid motion `x ↦ R x + v` (`R ∈ O(3)`). -/
def H3 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (K K' : Set E3) (F F' : S2 → E3),
    IsSmoothConvexEmbedding K F →
    IsCompact K' → Convex ℝ K' → (interior K').Nonempty →
    ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F' →
    Function.Injective F' → Set.range F' = frontier K' →
    (∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F' p v) =
        inner ℝ u v) →
    ∃ (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3), ∀ p : S2, F' p = R (F p) + v

section Helpers

private lemma compact_convex_eq_convexHull_frontier {K : Set E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    K = convexHull ℝ (frontier K) := by
  apply Set.Subset.antisymm _ (convexHull_min hK_comp.isClosed.frontier_subset hK_conv)
  intro x hx
  by_cases hxf : x ∈ frontier K
  · exact subset_convexHull ℝ (frontier K) hxf
  · have hx_int : x ∈ interior K := by
      have hcl : x ∈ closure K := subset_closure hx
      rw [closure_eq_interior_union_frontier] at hcl
      exact hcl.resolve_right hxf
    let e : E3 := basisVec3 0
    have he_norm : ‖e‖ = 1 := by
      simp [e, basisVec3]
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall x
    have hray : ∀ u : E3, ‖u‖ = 1 →
        ∃ t : ℝ, 0 < t ∧ x + t • u ∈ frontier K := by
      intro u hu
      let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x + t • u ∈ K}
      have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using hx⟩
      have hS_bdd : BddAbove S := by
        refine ⟨R, fun t ht => ?_⟩
        have hmem : x + t • u ∈ Metric.closedBall x R := hR ht.2
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg ht.1] at hmem
        exact hmem
      have hS_closed : IsClosed S := by
        have h1 : IsClosed (Set.Ici (0 : ℝ)) := isClosed_Ici
        have h2 : IsClosed ((fun t : ℝ => x + t • u) ⁻¹' K) :=
          hK_comp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
        exact h1.inter h2
      let t₀ : ℝ := sSup S
      have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
      have ht₀_pos : 0 < t₀ := by
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
        have hmem : ε / 2 ∈ S := by
          refine ⟨by linarith, interior_subset (hball ?_)⟩
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
            Real.norm_of_nonneg (by linarith)]
          linarith
        exact lt_of_lt_of_le (by linarith) (le_csSup hS_bdd hmem)
      have hnot_int : x + t₀ • u ∉ interior K := by
        intro hint
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x + t₀ • u) hint
        have hmem : t₀ + ε / 2 ∈ S := by
          refine ⟨by linarith [ht₀_mem.1], interior_subset (hball ?_)⟩
          rw [Metric.mem_ball, dist_eq_norm]
          have hsub : x + (t₀ + ε / 2) • u - (x + t₀ • u) = (ε / 2) • u := by
            rw [add_smul]; abel
          rw [hsub, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
          linarith
        have hle : t₀ + ε / 2 ≤ t₀ := le_csSup hS_bdd hmem
        linarith
      exact ⟨t₀, ht₀_pos, ⟨subset_closure ht₀_mem.2, hnot_int⟩⟩
    obtain ⟨t₁, ht₁_pos, ht₁_fr⟩ := hray e he_norm
    obtain ⟨t₂, ht₂_pos, ht₂_fr⟩ := hray (-e) (by rw [norm_neg, he_norm])
    have hsum_pos : 0 < t₁ + t₂ := by linarith
    let a : ℝ := t₂ / (t₁ + t₂)
    let b : ℝ := t₁ / (t₁ + t₂)
    have ha : 0 ≤ a := div_nonneg ht₂_pos.le hsum_pos.le
    have hb : 0 ≤ b := div_nonneg ht₁_pos.le hsum_pos.le
    have hab : a + b = 1 := by
      dsimp only [a, b]
      field_simp [hsum_pos.ne']
      ring
    have hcomb : a • (x + t₁ • e) + b • (x + t₂ • (-e)) = x := by
      rw [smul_add, smul_add, smul_smul, smul_smul, smul_neg, ← add_assoc,
        add_right_comm (a • x) ((a * t₁) • e) (b • x), ← add_smul, hab, one_smul]
      have hcoeff : a * t₁ = b * t₂ := by
        dsimp only [a, b]
        field_simp [hsum_pos.ne']
      rw [hcoeff, add_assoc, add_neg_cancel, add_zero]
    rw [← hcomb]
    exact convex_convexHull ℝ (frontier K)
      (subset_convexHull ℝ (frontier K) ht₁_fr)
      (subset_convexHull ℝ (frontier K) ht₂_fr) ha hb hab

private lemma eq_image_of_frontier_eq {K₁ K₂ : Set E3}
    (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁)
    (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂)
    (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3)
    (hfr : frontier K₂ = (fun x => R x + v) '' frontier K₁) :
    K₂ = (fun x => R x + v) '' K₁ := by
  let φ : E3 →ᵃ[ℝ] E3 := R.toLinearMap.toAffineMap + AffineMap.const ℝ E3 v
  have hφ : (φ : E3 → E3) = fun x => R x + v := by
    ext x; rfl
  rw [compact_convex_eq_convexHull_frontier hK₂_comp hK₂_conv,
    compact_convex_eq_convexHull_frontier hK₁_comp hK₁_conv,
    ← hφ, AffineMap.image_convexHull, hφ, hfr]

private lemma mem_orth_eq_smul_unit
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {p : S2} (L : TangentSpace (𝓡 2) p →L[ℝ] E3)
    (hL_iso : ∀ u v : TangentSpace (𝓡 2) p, inner ℝ (L u) (L v) = inner ℝ u v)
    {n z : E3} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ n (L v) = 0)
    (hz_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ z (L v) = 0) :
    z = (inner ℝ z n) • n := by
  let W : Submodule ℝ E3 := LinearMap.range L.toLinearMap
  have hL_inj : Function.Injective L.toLinearMap := by
    intro u₁ u₂ h
    have h0 : L (u₁ - u₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    have hnorm : inner ℝ (u₁ - u₂) (u₁ - u₂) = 0 := by
      rw [← hL_iso, h0, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)
  have hW_dim : Module.finrank ℝ W = 2 := by
    rw [LinearMap.finrank_range_of_inj hL_inj]
    show Module.finrank ℝ E2 = 2
    simp [E2]
  have hE3_dim : Module.finrank ℝ E3 = 3 := by simp [E3]
  have hW_orth_dim : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal W
    omega
  have hn_mem : n ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm]
    exact hn_orth v
  have hz_mem : z ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    rw [real_inner_comm]
    exact hz_orth v
  let u : E3 := z - (inner ℝ z n) • n
  have hu_mem : u ∈ Wᗮ := Wᗮ.sub_mem hz_mem (Wᗮ.smul_mem _ hn_mem)
  have hu_orth_n : inner ℝ u n = 0 := by
    dsimp only [u]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hn_norm]
    simp
  by_contra hne
  have hu_ne : u ≠ 0 := sub_ne_zero.mpr hne
  have hn_ne : n ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
  let f : Fin 2 → Wᗮ := ![⟨n, hn_mem⟩, ⟨u, hu_mem⟩]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb : g 0 • n + g 1 • u = 0 := by
      have := congr_arg Subtype.val hg
      simpa [f, Fin.sum_univ_two] using this
    have h0 : g 0 = 0 := by
      have hdot := congr_arg (fun w => inner ℝ w n) hcomb
      rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left,
        real_inner_self_eq_norm_sq, hn_norm, hu_orth_n] at hdot
      simp at hdot
      exact hdot
    have h1 : g 1 = 0 := by
      rw [h0, zero_smul, zero_add, smul_eq_zero] at hcomb
      exact hcomb.resolve_right hu_ne
    intro i; fin_cases i
    · exact h0
    · exact h1
  have hle : 2 ≤ Module.finrank ℝ Wᗮ := by
    simpa using hli.fintype_card_le_finrank
  omega

private lemma orth_unit_eq_or_neg
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {p : S2} (L : TangentSpace (𝓡 2) p →L[ℝ] E3)
    (hL_iso : ∀ u v : TangentSpace (𝓡 2) p, inner ℝ (L u) (L v) = inner ℝ u v)
    {n w : E3} (hn_norm : ‖n‖ = 1) (hw_norm : ‖w‖ = 1)
    (hn_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ n (L v) = 0)
    (hw_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ w (L v) = 0) :
    w = n ∨ w = -n := by
  have hsmul := mem_orth_eq_smul_unit L hL_iso hn_norm hn_orth hw_orth
  have habs : |inner ℝ w n| = 1 := by
    have h := congr_arg norm hsmul
    rw [hw_norm, norm_smul, hn_norm, mul_one, Real.norm_eq_abs] at h
    exact h.symm
  rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
  · left; rw [hsmul, h1, one_smul]
  · right; rw [hsmul, h2, neg_one_smul]

private lemma second_deriv_nonpos_of_isLocalMax
    {g g' : ℝ → ℝ} {g'' : ℝ}
    (hg : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t)
    (hg' : HasDerivAt g' g'' 0) (hg'0 : g' 0 = 0)
    (hmax : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0) :
    g'' ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hslope : Tendsto (fun t : ℝ => (g' t - g' 0) / t) (𝓝[>] 0) (𝓝 g'') := by
    have h := hg'.tendsto_slope_zero_right
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hpos_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g' t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (g' t - g' 0) / t :=
      hslope.eventually (lt_mem_nhds hpos)
    filter_upwards [h1, self_mem_nhdsWithin] with t ht htpos
    rw [Set.mem_Ioi] at htpos
    rw [hg'0, sub_zero, div_pos_iff_of_pos_right htpos] at ht
    exact ht
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt g (g' s) s) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) t, 0 < g' s) ∧
      g t ≤ g 0 := by
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp hg
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp hmax
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos_ev)
    let δ : ℝ := min (min δ₁ δ₂) ε
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) hε
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) ?_
    intro t ht
    refine ⟨fun s hs => h1 ?_, fun s hs => h3 ?_ hs.1, h2 ?_⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      exact lt_of_le_of_lt hs.2 (lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_left _ _)))
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
      exact lt_trans hs.2 (lt_of_lt_of_le ht.2 (min_le_right _ _))
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact lt_of_lt_of_le ht.2 (le_trans (min_le_left _ _) (min_le_right _ _))
  obtain ⟨t, ⟨hderiv, hgt, hle⟩, ht_pos⟩ := (hall.and self_mem_nhdsWithin).exists
  have hcont : ContinuousOn g (Set.Icc 0 t) :=
    fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
  have hdiff : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt g (g' s) s :=
    fun s hs => hderiv s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨c, hc, hslope_eq⟩ := exists_hasDerivAt_eq_slope g g' ht_pos hcont hdiff
  have hgc_pos : 0 < g' c := hgt c hc
  have hgc_nonpos : g' c ≤ 0 := by
    rw [hslope_eq]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
  linarith

private lemma isConnected_S2 : IsConnected (Set.univ : Set S2) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hfin]
    norm_num
  have hc : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp hc
  exact isConnected_univ

private lemma mfderiv_comp_extChartAt_symm
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G) (p₀ : S2)
    {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) (u : E2) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) := by
  have hG_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y) :=
    (hG ((extChartAt (𝓡 2) p₀).symm y)).mdifferentiableAt (by simp)
  have hsymm_diff : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y := by
    have h := (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := (1 : ℕ∞)) p₀ y hy).mdifferentiableWithinAt (by simp)
    exact h.mdifferentiableAt ((isOpen_extChartAt_target p₀).mem_nhds hy)
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) :=
    congr_arg (fun T => T u) (mfderiv_comp y hG_diff hsymm_diff)
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y =
      fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y := mfderiv_eq_fderiv
  exact (congr_arg (fun T => T u) h2).symm.trans h1

private lemma fderiv_comp_extChartAt_symm_self
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G) (p₀ : S2) (v : TangentSpace (𝓡 2) p₀) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀ p₀) v =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G p₀ v := by
  have hG_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G p₀ := (hG p₀).mdifferentiableAt (by simp)
  have h2 : fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀ p₀) =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G p₀ := by
    rw [hG_diff.mfderiv]
    simp only [writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rfl
  exact congr_arg (fun T => T v) h2

private lemma contDiffAt_comp_extChartAt_symm
    {G : S2 → E3} {m : ℕ∞} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) m G) (p₀ : S2)
    {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) :
    ContDiffAt ℝ m (G ∘ (extChartAt (𝓡 2) p₀).symm) y := by
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2) m (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀).target :=
    contMDiffOn_extChartAt_symm p₀
  have h2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) m (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀).target :=
    hG.comp_contMDiffOn h1
  have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) m (G ∘ (extChartAt (𝓡 2) p₀).symm) y :=
    (h2 y hy).contMDiffAt ((isOpen_extChartAt_target p₀).mem_nhds hy)
  exact contMDiffAt_iff_contDiffAt.mp h3

private lemma isOutwardUnitNormal_of_isC3ConvexEmbedding_and_posSemidef
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {K : Set E3} {F N : S2 → E3}
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hK_int : (interior K).Nonempty)
    (hF_range : Set.range F = frontier K)
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p (B p v))
    (hPSD : IsPosSemidefEndom B) :
    ∀ (p : S2) (x : E3), x ∈ K → inner ℝ (x - F p) (N p) ≤ 0 := by
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N := hN_c2.of_le (by norm_num)
  obtain ⟨x₀, hx₀⟩ := hK_int
  -- Step 1: At every p, Hahn-Banach gives a supporting unit vector w ∈ {N p, -N p}
  have hsupp : ∀ p : S2,
      (∀ x ∈ K, inner ℝ (x - F p) (N p) ≤ 0) ∨
      (∀ x ∈ K, inner ℝ (x - F p) (-N p) ≤ 0) := by
    intro p
    have hFp_fr : F p ∈ frontier K := by rw [← hF_range]; exact ⟨p, rfl⟩
    have hFp_not_int : F p ∉ interior K := hFp_fr.2
    obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hFp_not_int
    let w₀ : E3 := (InnerProductSpace.toDual ℝ E3).symm f
    have hw₀_lt : ∀ y ∈ interior K, inner ℝ (y - F p) w₀ < 0 := by
      intro y hy
      rw [inner_sub_left, real_inner_comm w₀ y, real_inner_comm w₀ (F p),
        InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
      linarith [hf y hy]
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0
      have := hw₀_lt x₀ hx₀
      rw [h0, inner_zero_right] at this
      exact lt_irrefl 0 this
    let w : E3 := ‖w₀‖⁻¹ • w₀
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)
    have hw_le : ∀ x ∈ K, inner ℝ (x - F p) w ≤ 0 := by
      have hcl : closure (interior K) = K := by
        rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩,
          hK_comp.isClosed.closure_eq]
      intro x hx
      rw [← hcl] at hx
      have hclosed : IsClosed {y : E3 | inner ℝ (y - F p) w ≤ 0} :=
        isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
      refine closure_minimal (fun y hy => ?_) hclosed hx
      change inner ℝ (y - F p) (‖w₀‖⁻¹ • w₀) ≤ 0
      rw [inner_smul_right]
      exact (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne)) (hw₀_lt y hy)).le
    have hw_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ w (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) = 0 := by
      intro v
      let e := extChartAt (𝓡 2) p
      let y₀ : E2 := e p
      have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
      have hsymm_y₀ : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
      let u : E2 := v
      let γ : ℝ → E2 := fun t => y₀ + t • u
      let φ : ℝ → ℝ := fun t => inner ℝ ((F ∘ e.symm) (γ t) - F p) w
      have hγ0 : γ 0 = y₀ := by simp [γ]
      have hF_diff : DifferentiableAt ℝ (F ∘ e.symm) y₀ :=
        (contDiffAt_comp_extChartAt_symm hF_c1 p hy₀).differentiableAt (by simp)
      have hγ_deriv : HasDerivAt γ u 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
        rwa [one_smul] at h
      have hcomp_deriv : HasDerivAt (fun t => (F ∘ e.symm) (γ t)) (fderiv ℝ (F ∘ e.symm) y₀ u) 0 := by
        have hFd : HasFDerivAt (F ∘ e.symm) (fderiv ℝ (F ∘ e.symm) y₀) (γ 0) := by
          rw [hγ0]; exact hF_diff.hasFDerivAt
        exact hFd.comp_hasDerivAt 0 hγ_deriv
      have hφ_deriv : HasDerivAt φ (inner ℝ (fderiv ℝ (F ∘ e.symm) y₀ u) w) 0 := by
        have h1 : HasDerivAt (fun t => (F ∘ e.symm) (γ t) - F p) (fderiv ℝ (F ∘ e.symm) y₀ u) 0 :=
          hcomp_deriv.sub_const (F p)
        have h2 := h1.inner ℝ (hasDerivAt_const (0 : ℝ) w)
        simpa [φ] using h2
      have hφ_max : IsLocalMax φ 0 := by
        have hopen : IsOpen e.target := isOpen_extChartAt_target p
        have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.target :=
          hγ_deriv.continuousAt.eventually (hopen.mem_nhds (by rw [hγ0]; exact hy₀))
        filter_upwards [hev] with t _
        have hmem : F (e.symm (γ t)) ∈ K := by
          have hfr : F (e.symm (γ t)) ∈ frontier K := by rw [← hF_range]; exact ⟨_, rfl⟩
          exact hK_comp.isClosed.frontier_subset hfr
        have hle : φ t ≤ 0 := hw_le _ hmem
        have h0 : φ 0 = 0 := by simp [φ, γ, hsymm_y₀]
        linarith
      have hderiv0 : inner ℝ (fderiv ℝ (F ∘ e.symm) y₀ u) w = 0 :=
        hφ_max.hasDerivAt_eq_zero hφ_deriv
      have heval : fderiv ℝ (F ∘ e.symm) y₀ u = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v :=
        fderiv_comp_extChartAt_symm_self hF_c1 p v
      have h1 : inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v) w = 0 := by
        rw [← heval]; exact hderiv0
      let z : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F p v
      change inner ℝ w z = 0
      rw [real_inner_comm]
      exact h1
    rcases orth_unit_eq_or_neg (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p) (hF_iso p)
        (hN_unit p).1 hw_norm (hN_unit p).2 hw_orth with hw_eq | hw_eq
    · left; simpa [hw_eq] using hw_le
    · right; simpa [hw_eq] using hw_le
  -- Step 2: The continuous function s(p) = ⟨x₀ - F p, N p⟩ is nowhere zero on connected S²
  let s : S2 → ℝ := fun p => inner ℝ (x₀ - F p) (N p)
  have hs_cont : Continuous s :=
    (continuous_const.sub hF_c1.continuous).inner hN_c1.continuous
  have hs_ne : ∀ p : S2, s p ≠ 0 := by
    intro p
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
    rcases hsupp p with hpos | hneg
    · have hmem : x₀ + (ε / 2) • N p ∈ K := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, (hN_unit p).1,
          mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hle := hpos _ hmem
      have hcalc : inner ℝ (x₀ + (ε / 2) • N p - F p) (N p) = s p + ε / 2 := by
        have hsub : x₀ + (ε / 2) • N p - F p = (x₀ - F p) + (ε / 2) • N p := by abel
        rw [hsub, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, (hN_unit p).1]
        simp [s]
      linarith
    · have hmem : x₀ + (ε / 2) • (-N p) ∈ K := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
          (hN_unit p).1, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hle := hneg _ hmem
      have hcalc : inner ℝ (x₀ + (ε / 2) • (-N p) - F p) (-N p) = -s p + ε / 2 := by
        have hsub : x₀ + (ε / 2) • (-N p) - F p = (x₀ - F p) + (ε / 2) • (-N p) := by abel
        rw [hsub, inner_add_left, inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq,
          norm_neg, (hN_unit p).1]
        simp [s]
      linarith
  -- Step 3: At a global maximizer p₀ of ‖F p - x₀‖², show s p₀ < 0 via 2nd derivative
  have hS2_ne : (Set.univ : Set S2).Nonempty := isConnected_S2.nonempty
  have hdist_cont : Continuous (fun p : S2 => ‖F p - x₀‖ ^ 2) :=
    ((hF_c1.continuous.sub continuous_const).norm).pow 2
  obtain ⟨p₀, -, hp₀_max⟩ := isCompact_univ.exists_isMaxOn hS2_ne hdist_cont.continuousOn
  have hs_p₀_neg : s p₀ < 0 := by
    let e := extChartAt (𝓡 2) p₀
    let y₀ : E2 := e p₀
    have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
    have hsymm_y₀ : e.symm y₀ = p₀ := e.left_inv (mem_extChartAt_source p₀)
    have hF_c2_y₀ : ContDiffAt ℝ 2 (F ∘ e.symm) y₀ :=
      (contDiffAt_comp_extChartAt_symm hF_c3 p₀ hy₀).of_le (by norm_num)
    have hN_c1_y₀ : ContDiffAt ℝ 1 (N ∘ e.symm) y₀ :=
      contDiffAt_comp_extChartAt_symm hN_c1 p₀ hy₀
    -- First show F p₀ - x₀ is orthogonal to range(dF p₀), hence F p₀ - x₀ = c • N p₀
    have hFp₀_orth : ∀ v : TangentSpace (𝓡 2) p₀,
        inner ℝ (F p₀ - x₀) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p₀ v) = 0 := by
      intro v
      let u : E2 := v
      let γ : ℝ → E2 := fun t => y₀ + t • u
      let f₁ : ℝ → E3 := fun t => (F ∘ e.symm) (γ t) - x₀
      have hγ0 : γ 0 = y₀ := by simp [γ]
      have hγ_d : HasDerivAt γ u 0 := by
        have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
        rwa [one_smul] at h
      have hf₁_d : HasDerivAt f₁ (fderiv ℝ (F ∘ e.symm) y₀ u) 0 := by
        have hFd : HasFDerivAt (F ∘ e.symm) (fderiv ℝ (F ∘ e.symm) y₀) (γ 0) := by
          rw [hγ0]; exact (hF_c2_y₀.differentiableAt (by norm_num)).hasFDerivAt
        exact (hFd.comp_hasDerivAt 0 hγ_d).sub_const x₀
      have hsq_d : HasDerivAt (fun t => inner ℝ (f₁ t) (f₁ t))
          (2 * inner ℝ (f₁ 0) (fderiv ℝ (F ∘ e.symm) y₀ u)) 0 := by
        have h := hf₁_d.inner ℝ hf₁_d
        rw [real_inner_comm (f₁ 0) (fderiv ℝ (F ∘ e.symm) y₀ u), ← two_mul] at h
        exact h
      have hsq_max : IsLocalMax (fun t => inner ℝ (f₁ t) (f₁ t)) 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        have hle := hp₀_max (Set.mem_univ (e.symm (γ t)))
        simpa [f₁, γ, hsymm_y₀, real_inner_self_eq_norm_sq] using hle
      have h0 := hsq_max.hasDerivAt_eq_zero hsq_d
      have heval : fderiv ℝ (F ∘ e.symm) y₀ u = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p₀ v :=
        fderiv_comp_extChartAt_symm_self hF_c1 p₀ v
      have hf10 : f₁ 0 = F p₀ - x₀ := by simp [f₁, γ, hsymm_y₀]
      rw [hf10, heval] at h0
      linarith
    let c : ℝ := inner ℝ (F p₀ - x₀) (N p₀)
    have hFp₀_eq : F p₀ - x₀ = c • N p₀ :=
      mem_orth_eq_smul_unit (mfderiv (𝓡 2) 𝓘(ℝ, E3) F p₀) (hF_iso p₀)
        (hN_unit p₀).1 (hN_unit p₀).2 hFp₀_orth
    have hc_eq : c = -s p₀ := by
      dsimp only [c, s]
      rw [← inner_neg_left, neg_sub]
    -- Now take the 1D curve along u = basisVec2 0
    let u : E2 := basisVec2 0
    let γ : ℝ → E2 := fun t => y₀ + t • u
    let f : ℝ → E3 := fun t => (F ∘ e.symm) (γ t) - x₀
    let n : ℝ → E3 := fun t => (N ∘ e.symm) (γ t)
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hγ_c2 : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hf_c2 : ContDiffAt ℝ 2 f 0 := by
      have hcomp : ContDiffAt ℝ 2 ((F ∘ e.symm) ∘ γ) 0 :=
        (by rwa [hγ0] : ContDiffAt ℝ 2 (F ∘ e.symm) (γ 0)).comp 0 hγ_c2.contDiffAt
      exact hcomp.sub contDiffAt_const
    have hn_c1 : ContDiffAt ℝ 1 n 0 := by
      have hcomp : ContDiffAt ℝ 1 ((N ∘ e.symm) ∘ γ) 0 :=
        (by rwa [hγ0] : ContDiffAt ℝ 1 (N ∘ e.symm) (γ 0)).comp 0 (hγ_c2.of_le (by norm_num)).contDiffAt
      exact hcomp
    have hf_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (deriv f t) t := by
      filter_upwards [hf_c2.eventually (by simp)] with t ht
      exact (ht.differentiableAt (by norm_num)).hasDerivAt
    have hf_dderiv : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by
      have h1 : ContDiffAt ℝ 1 (deriv f) 0 := by
        have h := hf_c2.fderiv_right (m := 1) (by norm_num)
        have heq : deriv f = fun t => fderiv ℝ f t 1 := by
          funext t; exact (fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := f) (x := t)).symm
        rw [heq]
        exact h.clm_apply contDiffAt_const
      exact (h1.differentiableAt (by simp)).hasDerivAt
    have hn_deriv : HasDerivAt n (deriv n 0) 0 :=
      (hn_c1.differentiableAt (by simp)).hasDerivAt
    -- g(t) = ‖f t‖² has local max at 0, so g''(0) ≤ 0
    let g : ℝ → ℝ := fun t => inner ℝ (f t) (f t)
    let g' : ℝ → ℝ := fun t => 2 * inner ℝ (f t) (deriv f t)
    have hg_deriv_ev : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt g (g' t) t := by
      filter_upwards [hf_deriv_ev] with t ht
      have h := ht.inner ℝ ht
      rw [real_inner_comm (f t) (deriv f t), ← two_mul] at h
      exact h
    have hg'_deriv : HasDerivAt g'
        (2 * (inner ℝ (deriv f 0) (deriv f 0) + inner ℝ (f 0) (deriv (deriv f) 0))) 0 := by
      have hf0 : HasDerivAt f (deriv f 0) 0 := hf_deriv_ev.self_of_nhds
      rw [add_comm]
      exact (hf0.inner ℝ hf_dderiv).const_mul 2
    have hγ_d : ∀ t : ℝ, HasDerivAt γ u t := fun t => by
      have h := ((hasDerivAt_id t).smul_const u).const_add y₀
      rwa [one_smul] at h
    have hf_deriv_formula : ∀ᶠ t in 𝓝 (0 : ℝ),
        deriv f t = mfderiv (𝓡 2) 𝓘(ℝ, E3) F (e.symm (γ t))
          (mfderiv (𝓡 2) (𝓡 2) e.symm (γ t) u) := by
      have hopen : IsOpen e.target := isOpen_extChartAt_target p₀
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ e.target :=
        (hγ_c2.continuous.continuousAt).eventually (hopen.mem_nhds (by rw [hγ0]; exact hy₀))
      filter_upwards [hev] with t ht
      have hFd : DifferentiableAt ℝ (F ∘ e.symm) (γ t) :=
        (contDiffAt_comp_extChartAt_symm hF_c1 p₀ ht).differentiableAt (by simp)
      have h1 : HasDerivAt f (fderiv ℝ (F ∘ e.symm) (γ t) u) t :=
        (hFd.hasFDerivAt.comp_hasDerivAt t (hγ_d t)).sub_const x₀
      rw [h1.deriv]
      exact mfderiv_comp_extChartAt_symm hF_c1 p₀ ht u
    let v₀ : TangentSpace (𝓡 2) p₀ := u
    have hdf0 : deriv f 0 = mfderiv (𝓡 2) 𝓘(ℝ, E3) F p₀ v₀ := by
      have hFd : HasFDerivAt (F ∘ e.symm) (fderiv ℝ (F ∘ e.symm) y₀) (γ 0) := by
        rw [hγ0]; exact ((contDiffAt_comp_extChartAt_symm hF_c1 p₀ hy₀).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasDerivAt f (fderiv ℝ (F ∘ e.symm) y₀ u) 0 :=
        (hFd.comp_hasDerivAt 0 (hγ_d 0)).sub_const x₀
      rw [h1.deriv]
      exact fderiv_comp_extChartAt_symm_self hF_c1 p₀ v₀
    have hn_deriv_0 : deriv n 0 = mfderiv (𝓡 2) 𝓘(ℝ, E3) N p₀ v₀ := by
      have hNd : HasFDerivAt (N ∘ e.symm) (fderiv ℝ (N ∘ e.symm) y₀) (γ 0) := by
        rw [hγ0]; exact ((contDiffAt_comp_extChartAt_symm hN_c1 p₀ hy₀).differentiableAt (by simp)).hasFDerivAt
      have h1 : HasDerivAt n (fderiv ℝ (N ∘ e.symm) y₀ u) 0 :=
        hNd.comp_hasDerivAt 0 (hγ_d 0)
      rw [h1.deriv]
      exact fderiv_comp_extChartAt_symm_self hN_c1 p₀ v₀
    -- Show ⟨n t, deriv f t⟩ = 0 near 0, then differentiate at 0
    have hnf_zero_ev : ∀ᶠ t in 𝓝 (0 : ℝ), inner ℝ (n t) (deriv f t) = 0 := by
      filter_upwards [hf_deriv_formula] with t ht
      rw [ht]
      exact (hN_unit (e.symm (γ t))).2 _
    have hnf_deriv_0 : inner ℝ (deriv n 0) (deriv f 0) + inner ℝ (n 0) (deriv (deriv f) 0) = 0 := by
      have h1 : HasDerivAt (fun t => inner ℝ (n t) (deriv f t))
          (inner ℝ (n 0) (deriv (deriv f) 0) + inner ℝ (deriv n 0) (deriv f 0)) 0 :=
        hn_deriv.inner ℝ hf_dderiv
      have h2 : HasDerivAt (fun t => inner ℝ (n t) (deriv f t)) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hnf_zero_ev
      linarith [h1.unique h2]
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have h00 := congr_arg (fun w : E2 => w 0) h0
      simp [v₀, u, basisVec2] at h00
      change (1 : ℝ) = 0 at h00
      norm_num at h00
    have hf0_eq : f 0 = F p₀ - x₀ := by simp [f, γ, hsymm_y₀]
    have hn0_eq : n 0 = N p₀ := by simp [n, γ, hsymm_y₀]
    have hg'0 : g' 0 = 0 := by
      dsimp only [g']
      rw [hf0_eq, hdf0, hFp₀_orth v₀, mul_zero]
    have hg_max : ∀ᶠ t in 𝓝 (0 : ℝ), g t ≤ g 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hle := hp₀_max (Set.mem_univ (e.symm (γ t)))
      simpa [g, f, γ, hsymm_y₀, real_inner_self_eq_norm_sq] using hle
    have hg''_nonpos := second_deriv_nonpos_of_isLocalMax hg_deriv_ev hg'_deriv hg'0 hg_max
    have hv₀_pos : 0 < inner ℝ v₀ v₀ := real_inner_self_pos.mpr hv₀_ne
    have hnorm_df0 : inner ℝ (deriv f 0) (deriv f 0) = inner ℝ v₀ v₀ := by
      rw [hdf0]
      exact hF_iso p₀ v₀ v₀
    have hdn_df : inner ℝ (deriv n 0) (deriv f 0) = inner ℝ (B p₀ v₀) v₀ := by
      rw [hn_deriv_0, hdf0, hWeing p₀ v₀]
      exact hF_iso p₀ (B p₀ v₀) v₀
    have hpsd : 0 ≤ inner ℝ (B p₀ v₀) v₀ := hPSD p₀ v₀
    have hnd2f : inner ℝ (n 0) (deriv (deriv f) 0) = -inner ℝ (B p₀ v₀) v₀ := by linarith
    have hf0_d2f : inner ℝ (f 0) (deriv (deriv f) 0) = -c * inner ℝ (B p₀ v₀) v₀ := by
      rw [hf0_eq, hFp₀_eq, inner_smul_left]
      simp only [conj_trivial]
      rw [← hn0_eq, hnd2f]
      ring
    have hc_pos : 0 < c := by nlinarith
    linarith
  -- Step 4: Since s is continuous, nowhere zero on connected S², and s p₀ < 0, s p < 0 for all p
  have hs_neg : ∀ p : S2, s p < 0 := by
    intro p
    by_contra hge
    push Not at hge
    have hpos : 0 < s p := lt_of_le_of_ne hge (hs_ne p).symm
    have hmem : (0 : ℝ) ∈ s '' Set.univ := by
      have himg : IsConnected (s '' Set.univ) := isConnected_S2.image s hs_cont.continuousOn
      exact himg.isPreconnected.Icc_subset ⟨p₀, Set.mem_univ p₀, rfl⟩ ⟨p, Set.mem_univ p, rfl⟩
        ⟨hs_p₀_neg.le, hpos.le⟩
    rcases hmem with ⟨q, -, hq⟩
    exact hs_ne q hq
  -- Step 5: For every p, s p < 0 selects the outward branch from hsupp p
  intro p x hx
  rcases hsupp p with hpos | hneg
  · exact hpos x hx
  · exfalso
    have hle := hneg x₀ (interior_subset hx₀)
    have hsp := hs_neg p
    rw [inner_neg_right] at hle
    change inner ℝ (x₀ - F p) (N p) < 0 at hsp
    linarith

private lemma mfderiv_linearIsometryEquiv_add_const
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G)
    (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3) (p : S2) (u : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => R (G q) + v) p u =
      R (mfderiv (𝓡 2) 𝓘(ℝ, E3) G p u) := by
  let φ : E3 → E3 := fun x => R x + v
  have hφ_fderiv : HasFDerivAt φ R.toContinuousLinearMap (G p) := by
    simpa [φ] using R.toContinuousLinearMap.hasFDerivAt.add_const v
  have hφ_mdiff : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) φ (G p) R.toContinuousLinearMap :=
    hφ_fderiv.hasMFDerivAt
  have hG_mdiff : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) G p (mfderiv (𝓡 2) 𝓘(ℝ, E3) G p) :=
    ((hG p).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congr_arg (fun T => T u) (hφ_mdiff.comp p hG_mdiff).mfderiv

private lemma shapeOp_eq_of_congruent_convex_embeddings
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {K₁ K₂ : Set E3} {F₁ N₁ F₂ N₂ : S2 → E3}
    {B₁ B₂ : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hK₁_comp : IsCompact K₁) (hK₁_conv : Convex ℝ K₁) (hK₁_int : (interior K₁).Nonempty)
    (hF₁_range : Set.range F₁ = frontier K₁)
    (hK₂_comp : IsCompact K₂) (hK₂_conv : Convex ℝ K₂)
    (hF₂_range : Set.range F₂ = frontier K₂)
    (hF₁_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F₁)
    (hN₁_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N₁)
    (hF₁_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v) = inner ℝ u v)
    (hN₁_unit : ∀ p : S2, ‖N₁ p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N₁ p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v) = 0)
    (hWeing₁ : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N₁ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B₁ p v))
    (hF₂_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) = inner ℝ u v)
    (hN₂_unit : ∀ p : S2, ‖N₂ p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N₂ p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) = 0)
    (hWeing₂ : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N₂ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p (B₂ p v))
    (hOut₁ : ∀ (p : S2) (x : E3), x ∈ K₁ → inner ℝ (x - F₁ p) (N₁ p) ≤ 0)
    (hOut₂ : ∀ (p : S2) (x : E3), x ∈ K₂ → inner ℝ (x - F₂ p) (N₂ p) ≤ 0)
    (R : E3 ≃ₗᵢ[ℝ] E3) (v : E3)
    (hCong : ∀ p : S2, F₂ p = R (F₁ p) + v) :
    B₂ = B₁ := by
  have hF₁_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F₁ := hF₁_c3.of_le (by norm_num)
  have hN₁_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N₁ := hN₁_c2.of_le (by norm_num)
  have hF₂_eq : F₂ = fun q => R (F₁ q) + v := funext hCong
  have hfr : frontier K₂ = (fun x => R x + v) '' frontier K₁ := by
    rw [← hF₂_range, ← hF₁_range, hF₂_eq]
    exact Set.range_comp (fun x => R x + v) F₁
  have hK₂_eq : K₂ = (fun x => R x + v) '' K₁ :=
    eq_image_of_frontier_eq hK₁_comp hK₁_conv hK₂_comp hK₂_conv R v hfr
  have hdF₂ : ∀ (p : S2) (u : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p u = R (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p u) := by
    intro p u
    rw [hF₂_eq]
    exact mfderiv_linearIsometryEquiv_add_const hF₁_c1 R v p u
  obtain ⟨x₀, hx₀⟩ := hK₁_int
  have hN₂_eq : N₂ = fun q => R (N₁ q) + 0 := by
    funext p
    rw [add_zero]
    have hRN₁_norm : ‖R (N₁ p)‖ = 1 := by
      rw [R.norm_map, (hN₁_unit p).1]
    have hRN₁_orth : ∀ u : TangentSpace (𝓡 2) p,
        inner ℝ (R (N₁ p)) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p u) = 0 := by
      intro u
      rw [hdF₂ p u]
      let w : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p u
      change inner ℝ (R (N₁ p)) (R w) = 0
      rw [R.inner_map_map]
      exact (hN₁_unit p).2 u
    rcases orth_unit_eq_or_neg (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p) (hF₂_iso p)
        hRN₁_norm (hN₂_unit p).1 hRN₁_orth (hN₂_unit p).2 with hpos | hneg
    · exact hpos
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      have hmem₁ : x₀ + (ε / 2) • N₁ p ∈ K₁ := by
        refine interior_subset (hball ?_)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          (hN₁_unit p).1, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have h1 := hOut₁ p _ hmem₁
      have h1' : inner ℝ (x₀ - F₁ p) (N₁ p) < 0 := by
        have hsub : x₀ + (ε / 2) • N₁ p - F₁ p = (x₀ - F₁ p) + (ε / 2) • N₁ p := by abel
        rw [hsub, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
          (hN₁_unit p).1] at h1
        simp at h1
        linarith
      have hmem₂ : R x₀ + v ∈ K₂ := by
        rw [hK₂_eq]
        exact ⟨x₀, interior_subset hx₀, rfl⟩
      have h2 := hOut₂ p _ hmem₂
      rw [hCong p, hneg, add_sub_add_right_eq_sub, ← map_sub, inner_neg_right,
        R.inner_map_map] at h2
      linarith
  have hdN₂ : ∀ (p : S2) (u : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N₂ p u = R (mfderiv (𝓡 2) 𝓘(ℝ, E3) N₁ p u) := by
    intro p u
    rw [hN₂_eq]
    exact mfderiv_linearIsometryEquiv_add_const hN₁_c1 R 0 p u
  funext p
  ext u
  have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p (B₂ p u) =
      R (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B₂ p u)) := hdF₂ p (B₂ p u)
  have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) N₂ p u =
      R (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B₁ p u)) := by
    rw [hdN₂ p u, hWeing₁ p u]
  have h3 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B₂ p u) =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B₁ p u) :=
    R.injective (h1.symm.trans ((hWeing₂ p u).symm.trans h2))
  have hsub : mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B₂ p u - B₁ p u) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr h3
  have hnorm : inner ℝ (B₂ p u - B₁ p u) (B₂ p u - B₁ p u) = 0 := by
    rw [← hF₁_iso p, hsub, inner_zero_left]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm)

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_283568_R1.H2 := by
  intro hBonnet hSacksteder hPogorelov _ _ K F hF B B' hB hB'
  obtain ⟨F₁, N₁, hF₁_c3, hN₁_c2, hF₁_iso, hN₁_unit, hWeing₁⟩ := hBonnet B hB
  obtain ⟨F₂, N₂, hF₂_c3, hN₂_c2, hF₂_iso, hN₂_unit, hWeing₂⟩ := hBonnet B' hB'
  obtain ⟨K₁, hK₁_comp, hK₁_conv, hK₁_int, hF₁_inj, hF₁_range⟩ :=
    hSacksteder K F hF B F₁ N₁ hB hF₁_c3 hN₁_c2 hF₁_iso hN₁_unit hWeing₁
  obtain ⟨K₂, hK₂_comp, hK₂_conv, hK₂_int, hF₂_inj, hF₂_range⟩ :=
    hSacksteder K F hF B' F₂ N₂ hB' hF₂_c3 hN₂_c2 hF₂_iso hN₂_unit hWeing₂
  obtain ⟨R₁, v₁, hCong₁⟩ :=
    hPogorelov K K₁ F F₁ hF hK₁_comp hK₁_conv hK₁_int hF₁_c3 hF₁_inj hF₁_range hF₁_iso
  obtain ⟨R₂, v₂, hCong₂⟩ :=
    hPogorelov K K₂ F F₂ hF hK₂_comp hK₂_conv hK₂_int hF₂_c3 hF₂_inj hF₂_range hF₂_iso
  let R : E3 ≃ₗᵢ[ℝ] E3 := R₁.symm.trans R₂
  let v : E3 := v₂ - R v₁
  have hCong : ∀ p : S2, F₂ p = R (F₁ p) + v := by
    intro p
    have h1 : F p = R₁.symm (F₁ p - v₁) := by
      rw [hCong₁ p, add_sub_cancel_right, R₁.symm_apply_apply]
    calc F₂ p = R₂ (F p) + v₂ := hCong₂ p
      _ = R₂ (R₁.symm (F₁ p - v₁)) + v₂ := by rw [h1]
      _ = R (F₁ p - v₁) + v₂ := rfl
      _ = R (F₁ p) - R v₁ + v₂ := by rw [map_sub]
      _ = R (F₁ p) + v := by dsimp only [v]; abel
  have hOut₁ := isOutwardUnitNormal_of_isC3ConvexEmbedding_and_posSemidef
    hK₁_comp hK₁_conv hK₁_int hF₁_range hF₁_c3 hN₁_c2 hF₁_iso hN₁_unit hWeing₁ hB.2.2.1
  have hOut₂ := isOutwardUnitNormal_of_isC3ConvexEmbedding_and_posSemidef
    hK₂_comp hK₂_conv hK₂_int hF₂_range hF₂_c3 hN₂_c2 hF₂_iso hN₂_unit hWeing₂ hB'.2.2.1
  exact shapeOp_eq_of_congruent_convex_embeddings
    hK₁_comp hK₁_conv hK₁_int hF₁_range hK₂_comp hK₂_conv hF₂_range
    hF₁_c3 hN₁_c2 hF₁_iso hN₁_unit hWeing₁ hF₂_iso hN₂_unit hWeing₂ hOut₁ hOut₂ R v hCong

end OMA.R_mo_283568_R1_H2_R1

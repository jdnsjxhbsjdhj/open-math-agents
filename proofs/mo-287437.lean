import OMAStatements.S_mo_287437
import Mathlib

namespace OMA_Helpers
open Metric Bornology

theorem linProper {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (hN : FiniteDimensional ℝ (LinearMap.ker (L : E →ₗ[ℝ] F)))
    (hR : IsClosed (Set.range L)) (r : ℝ) (K : Set F) (hK : IsCompact K) :
    IsCompact (closedBall 0 r ∩ {x | L x ∈ K}) := by
  set N := LinearMap.ker (L : E →ₗ[ℝ] F) with hNdef
  have hdec : ∀ x : E, ∃ a : N, ∃ b : Nᗮ, ‖a‖ ≤ ‖x‖ ∧ x = a + b ∧ L x = L b := by
    intro x
    have h1 : x = (N.orthogonalProjectionOnto x : E) + (Nᗮ.orthogonalProjectionOnto x : E) := by
      simpa using (N.starProjection_add_starProjection_orthogonal x).symm
    refine ⟨N.orthogonalProjectionOnto x, Nᗮ.orthogonalProjectionOnto x, ?_, h1, ?_⟩
    · have := N.starProjection.le_of_opNorm_le N.starProjection_norm_le x
      simpa using this
    · have h2 : L (N.orthogonalProjectionOnto x : E) = 0 :=
        (N.orthogonalProjectionOnto x).2
      conv_lhs => rw [h1]
      rw [map_add, h2, zero_add]
  let g : Nᗮ →L[ℝ] F := L.comp Nᗮ.subtypeL
  have hginj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h1 : (b : E) ∈ N := hb
    have h2 := b.2 (b : E) h1
    exact Subtype.ext (inner_self_eq_zero.mp h2)
  have hgr : Set.range g = Set.range L := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨a, b, -, -, h⟩ := hdec x
      exact ⟨b, h.symm⟩
  obtain ⟨C, hC⟩ := g.antilipschitz_of_injective_of_isClosed_range hginj (hgr ▸ hR)
  have hemb := hC.isClosedEmbedding g.uniformContinuous
  have hc1 : IsCompact (g ⁻¹' K) := hemb.isCompact_preimage hK
  have hc2 : IsCompact (closedBall (0 : N) r) := isCompact_closedBall 0 r
  have hc3 := (hc2.prod hc1).image (f := fun p : N × Nᗮ => (p.1 : E) + p.2) (by fun_prop)
  refine hc3.of_isClosed_subset
    (isClosed_closedBall.inter (hK.isClosed.preimage L.continuous)) ?_
  rintro x ⟨hx, hxK⟩
  obtain ⟨a, b, h1, h2, h3⟩ := hdec x
  refine ⟨(a, b), ⟨?_, ?_⟩, h2.symm⟩
  · rw [mem_closedBall_zero_iff] at hx ⊢
    exact h1.trans hx
  · change L b ∈ K
    rw [← h3]; exact hxK

theorem projClose {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Submodule ℝ F) [FiniteDimensional ℝ W] (y w : F) (hw : w ∈ W) :
    ‖W.starProjection y - y‖ ≤ 2 * ‖y - w‖ := by
  have h1 : W.starProjection w = w := Submodule.starProjection_eq_self_iff.mpr hw
  have h2 : W.starProjection y - y = W.starProjection (y - w) - (y - w) := by
    rw [map_sub, h1]; abel
  have h3 := W.starProjection.le_of_opNorm_le W.starProjection_norm_le (y - w)
  rw [h2]
  have := norm_sub_le (W.starProjection (y - w)) (y - w)
  linarith

end OMA_Helpers

open Metric Bornology in
theorem OMA.solution : type_of% @OMA.S_mo_287437.main := by
  intro E F _ _ _ _ _ _ L c hN hR hc hcc
  have hf : Continuous fun x => L x + c x := L.continuous.add hc
  have h1 : ∀ r K, IsCompact K → IsCompact (closedBall 0 r ∩ {x | L x + c x ∈ K}) := by
    intro r K hK
    have hK' : IsCompact K := hK
    refine (OMA_Helpers.linProper L hN hR r _
      ((hK'.prod (hcc r)).image continuous_sub)).of_isClosed_subset
      (isClosed_closedBall.inter (hK'.isClosed.preimage hf)) ?_
    rintro x ⟨hx, hxK⟩
    exact ⟨hx, ⟨(L x + c x, c x), ⟨hxK, subset_closure ⟨x, hx, rfl⟩⟩, by simp⟩⟩
  have h2 : IsCompact {x | L x + c x = 0} ↔ IsBounded {x | L x + c x = 0} := by
    refine ⟨fun h => h.isBounded, fun h => ?_⟩
    obtain ⟨r, hr⟩ := h.subset_closedBall 0
    have := h1 r {0} isCompact_singleton
    rwa [show closedBall 0 r ∩ {x | L x + c x ∈ ({0} : Set F)} = {x | L x + c x = 0} from
      Set.inter_eq_right.mpr hr] at this
  refine ⟨h1, h2, ?_, ?_⟩
  · intro S hS hSb hS0
    obtain ⟨r, hr⟩ := hSb.subset_closedBall 0
    have hδ : ∃ δ > 0, ∀ x ∈ S, δ ≤ ‖L x + c x‖ := by
      by_contra hcon
      push Not at hcon
      choose u huS hu using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
      have hlim : Filter.Tendsto (fun n => L (u n) + c (u n)) Filter.atTop (nhds 0) :=
        squeeze_zero_norm (fun n => (hu n).le) tendsto_one_div_add_atTop_nhds_zero_nat
      have hK := h1 r _ hlim.isCompact_insert_range
      obtain ⟨x, -, φ, hφ, hx⟩ := hK.tendsto_subseq (x := u)
        (fun n => ⟨hr (huS n), Set.mem_insert_of_mem _ ⟨n, rfl⟩⟩)
      exact hS0 x (hS.mem_of_tendsto hx (Filter.Eventually.of_forall fun n => huS _))
        (tendsto_nhds_unique ((hf.tendsto x).comp hx) (hlim.comp hφ.tendsto_atTop))
    obtain ⟨δ, hδ, hb⟩ := hδ
    obtain ⟨T, hT, hcov⟩ := Metric.totallyBounded_iff.mp (hcc r).totallyBounded (δ / 4)
      (by positivity)
    refine ⟨Submodule.span ℝ T, FiniteDimensional.span_of_finite ℝ hT, ?_⟩
    intro W W' _ _ hW hW' t ht x hx h0
    have hy := hcov (subset_closure ⟨x, hr hx, rfl⟩)
    simp only [Set.mem_iUnion, mem_ball, dist_eq_norm] at hy
    obtain ⟨w, hw, hyw⟩ := hy
    have a1 := OMA_Helpers.projClose W (c x) w (hW (Submodule.subset_span hw))
    have a2 := OMA_Helpers.projClose W' (c x) w (hW' (Submodule.subset_span hw))
    have e : L x + c x = -((1 - t) • (W.starProjection (c x) - c x)
        + t • (W'.starProjection (c x) - c x)) := by
      rw [eq_neg_iff_add_eq_zero, ← h0]
      module
    have b := hb x hx
    rw [e, norm_neg] at b
    have b1 := norm_add_le ((1 - t) • (W.starProjection (c x) - c x))
      (t • (W'.starProjection (c x) - c x))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at b1
    have b2 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr ht.2)
    have b3 := mul_le_mul_of_nonneg_left a2 ht.1
    nlinarith
  · intro hnc
    rw [h2] at hnc
    constructor
    · intro r
      by_contra hcon
      push Not at hcon
      exact hnc (isBounded_closedBall.subset
        (fun x hx => mem_closedBall_zero_iff.mpr (hcon x hx) : _ ⊆ closedBall (0 : E) r))
    · intro ht
      apply hnc
      have hs : ({0} : Set F)ᶜ ∈ cobounded F := isBounded_def.mp isBounded_singleton
      exact isBounded_def.mpr (ht hs)

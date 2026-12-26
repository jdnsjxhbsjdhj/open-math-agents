import OMAReductions.R_mo_283568_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H2_R1_H2

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1
  OMA.R_mo_283568_R1_H2_R1_H2_R1 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

section Section1_Basic

private lemma isConnected_S2_univ : IsConnected (Set.univ : Set S2) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank]
    have hfin : Module.finrank ℝ E3 = 3 := by simp [E3]
    rw [hfin]
    norm_num
  have hc : IsConnected (Metric.sphere (0 : E3) 1) :=
    isConnected_sphere hrank 0 zero_le_one
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.mp hc
  exact isConnected_univ

private lemma connectedSpace_S2 : ConnectedSpace S2 :=
  connectedSpace_iff_univ.mpr isConnected_S2_univ

private lemma locallyConnectedSpace_S2 : LocallyConnectedSpace S2 :=
  ChartedSpace.locallyConnectedSpace E2 S2

private lemma contDiffAt_comp_extChartAt_symm_E3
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

private lemma mfderiv_extChartAt_comp_symm (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma mfderiv_extChartAt_symm_comp (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma fderiv_comp_extChartAt_symm_E3
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G) (p₀ : S2)
    {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) (u : E2) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) := by
  have hs_mdiff : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y := by
    have h1 : ContMDiffOn (𝓡 2) (𝓡 2) 1 (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀).target :=
      contMDiffOn_extChartAt_symm p₀
    exact ((h1 y hy).contMDiffAt ((isOpen_extChartAt_target p₀).mem_nhds hy)).mdifferentiableAt
      (by simp)
  have hG_mdiff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y) :=
    (hG _).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) y hG_mdiff hs_mdiff
  have hmf : mfderiv (𝓡 2) 𝓘(ℝ, E3) (G ∘ (extChartAt (𝓡 2) p₀).symm) y =
      fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y := by
    rw [mfderiv_eq_fderiv]
  rw [← hmf, hcomp]
  rfl

private lemma fderiv_comp_extChartAt_symm_self_E3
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

private lemma mem_orth_eq_smul_unit_aux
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

private lemma mem_orth_two_eq_smul_unit
    {e₁ e₂ u w : E3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (hu : ‖u‖ = 1)
    (h12 : inner ℝ e₁ e₂ = 0) (hu1 : inner ℝ u e₁ = 0) (hu2 : inner ℝ u e₂ = 0)
    (hw1 : inner ℝ w e₁ = 0) (hw2 : inner ℝ w e₂ = 0) :
    w = (inner ℝ w u) • u := by
  let z : E3 := w - (inner ℝ w u) • u
  have hz1 : inner ℝ z e₁ = 0 := by
    dsimp only [z]
    rw [inner_sub_left, inner_smul_left, hw1, hu1]; simp
  have hz2 : inner ℝ z e₂ = 0 := by
    dsimp only [z]
    rw [inner_sub_left, inner_smul_left, hw2, hu2]; simp
  have hzu : inner ℝ z u = 0 := by
    dsimp only [z]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hu]; simp
  by_contra hne
  have hz_ne : z ≠ 0 := sub_ne_zero.mpr hne
  let f : Fin 4 → E3 := ![e₁, e₂, u, z]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomb : g 0 • e₁ + g 1 • e₂ + g 2 • u + g 3 • z = 0 := by
      simpa [f, Fin.sum_univ_four, add_assoc] using hg
    have hg0 : g 0 = 0 := by
      have hdot := congr_arg (fun x => inner ℝ x e₁) hcomb
      rw [inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_self_eq_norm_sq, he₁, real_inner_comm e₁ e₂, h12, hu1, hz1,
        inner_zero_left] at hdot
      simp at hdot
      exact hdot
    have hg1 : g 1 = 0 := by
      have hdot := congr_arg (fun x => inner ℝ x e₂) hcomb
      rw [inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        h12, real_inner_self_eq_norm_sq, he₂, hu2, hz2, inner_zero_left] at hdot
      simp at hdot
      exact hdot
    have hg2 : g 2 = 0 := by
      have hdot := congr_arg (fun x => inner ℝ x u) hcomb
      rw [inner_add_left, inner_add_left, inner_add_left,
        inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
        real_inner_comm u e₁, hu1, real_inner_comm u e₂, hu2,
        real_inner_self_eq_norm_sq, hu, hzu, inner_zero_left] at hdot
      simp at hdot
      exact hdot
    have hg3 : g 3 = 0 := by
      rw [hg0, hg1, hg2] at hcomb
      simp only [zero_smul, zero_add, smul_eq_zero] at hcomb
      exact hcomb.resolve_right hz_ne
    intro i; fin_cases i
    · exact hg0
    · exact hg1
    · exact hg2
    · exact hg3
  have hle : 4 ≤ Module.finrank ℝ E3 := by
    simpa using hli.fintype_card_le_finrank
  have h3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  omega

private lemma isCompact_closedConvexHull_range
    {F_B : S2 → E3} (hF_cont : Continuous F_B) :
    IsCompact (closedConvexHull ℝ (Set.range F_B)) := by
  have hcomp : IsCompact (Set.range F_B) := isCompact_range hF_cont
  have hbdd : Bornology.IsBounded (closedConvexHull ℝ (Set.range F_B)) := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact (isBounded_convexHull.mpr hcomp.isBounded).closure
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closedConvexHull hbdd

private lemma inner_sub_interior_ne_zero_of_not_mem_interior
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F_B N_B : S2 → E3} {x₀ : E3}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (hx₀ : x₀ ∈ interior (closedConvexHull ℝ (Set.range F_B)))
    (p : S2)
    (hp_not_int : F_B p ∉ interior (closedConvexHull ℝ (Set.range F_B))) :
    inner ℝ (F_B p - x₀) (N_B p) ≠ 0 := by
  let K : Set E3 := closedConvexHull ℝ (Set.range F_B)
  have hK_comp : IsCompact K := isCompact_closedConvexHull_range hF_c1.continuous
  have hK_conv : Convex ℝ K := convex_closedConvexHull
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hp_not_int
  let w₀ : E3 := (InnerProductSpace.toDual ℝ E3).symm f
  have hw₀_lt : ∀ y ∈ interior K, inner ℝ (y - F_B p) w₀ < 0 := by
    intro y hy
    rw [inner_sub_left, real_inner_comm w₀ y, real_inner_comm w₀ (F_B p),
      InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    linarith [hf y hy]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have := hw₀_lt x₀ hx₀
    rw [h0, inner_zero_right] at this
    exact lt_irrefl 0 this
  let w : E3 := ‖w₀‖⁻¹ • w₀
  have hw_lt : ∀ y ∈ interior K, inner ℝ (y - F_B p) w < 0 := by
    intro y hy
    dsimp only [w]
    rw [inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hw₀_ne)) (hw₀_lt y hy)
  have hw_le : ∀ x ∈ K, inner ℝ (x - F_B p) w ≤ 0 := by
    have hcl : closure (interior K) = K := by
      rw [hK_conv.closure_interior_eq_closure_of_nonempty_interior ⟨x₀, hx₀⟩,
        hK_comp.isClosed.closure_eq]
    intro x hx
    rw [← hcl] at hx
    have hclosed : IsClosed {y : E3 | inner ℝ (y - F_B p) w ≤ 0} :=
      isClosed_le ((continuous_id.sub continuous_const).inner continuous_const) continuous_const
    exact closure_minimal (fun y hy => (hw_lt y hy).le) hclosed hx
  have hw_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ w (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0 := by
    intro v
    let e := extChartAt (𝓡 2) p
    let y₀ : E2 := e p
    have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
    have hsymm_y₀ : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
    let u : E2 := v
    let γ : ℝ → E2 := fun t => y₀ + t • u
    let φ : ℝ → ℝ := fun t => inner ℝ ((F_B ∘ e.symm) (γ t) - F_B p) w
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hF_diff : DifferentiableAt ℝ (F_B ∘ e.symm) y₀ :=
      (contDiffAt_comp_extChartAt_symm_E3 hF_c1 p hy₀).differentiableAt (by simp)
    have hγ_deriv : HasDerivAt γ u 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
      rwa [one_smul] at h
    have hcomp_deriv : HasDerivAt (fun t => (F_B ∘ e.symm) (γ t)) (fderiv ℝ (F_B ∘ e.symm) y₀ u) 0 := by
      have hFd : HasFDerivAt (F_B ∘ e.symm) (fderiv ℝ (F_B ∘ e.symm) y₀) (γ 0) := by
        rw [hγ0]; exact hF_diff.hasFDerivAt
      exact hFd.comp_hasDerivAt 0 hγ_deriv
    have hφ_deriv : HasDerivAt φ (inner ℝ (fderiv ℝ (F_B ∘ e.symm) y₀ u) w) 0 := by
      have h1 : HasDerivAt (fun t => (F_B ∘ e.symm) (γ t) - F_B p) (fderiv ℝ (F_B ∘ e.symm) y₀ u) 0 :=
        hcomp_deriv.sub_const (F_B p)
      simpa [φ] using h1.inner ℝ (hasDerivAt_const (0 : ℝ) w)
    have hφ_max : IsLocalMax φ 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hmem : F_B (e.symm (γ t)) ∈ K :=
        subset_closedConvexHull ⟨e.symm (γ t), rfl⟩
      have hle : φ t ≤ 0 := hw_le _ hmem
      have h0 : φ 0 = 0 := by simp [φ, γ, hsymm_y₀]
      linarith
    have hderiv0 : inner ℝ (fderiv ℝ (F_B ∘ e.symm) y₀ u) w = 0 :=
      hφ_max.hasDerivAt_eq_zero hφ_deriv
    rw [fderiv_comp_extChartAt_symm_self_E3 hF_c1 p v] at hderiv0
    let z : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v
    change inner ℝ w z = 0
    rw [real_inner_comm]
    exact hderiv0
  have hsmul : w = (inner ℝ w (N_B p)) • N_B p :=
    mem_orth_eq_smul_unit_aux (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p) (hF_iso p)
      (hN_unit p).1 (hN_unit p).2 hw_orth
  have hlt := hw_lt x₀ hx₀
  rw [hsmul, inner_smul_right] at hlt
  intro hzero
  have hzero' : inner ℝ (x₀ - F_B p) (N_B p) = 0 := by
    have : x₀ - F_B p = -(F_B p - x₀) := by abel
    rw [this, inner_neg_left, hzero, neg_zero]
  rw [hzero', mul_zero] at hlt
  exact lt_irrefl 0 hlt

private lemma exists_not_mem_interior_closedConvexHull
    {F_B : S2 → E3} (hF_cont : Continuous F_B) :
    ∃ p : S2, F_B p ∉ interior (closedConvexHull ℝ (Set.range F_B)) := by
  let e₀ : E3 := basisVec3 0
  have he₀_norm : ‖e₀‖ = 1 := by
    dsimp only [e₀, basisVec3]
    simp
  have hcont : Continuous (fun p : S2 => inner ℝ (F_B p) e₀) :=
    hF_cont.inner continuous_const
  obtain ⟨p, -, hp_max⟩ := isCompact_univ.exists_isMaxOn isConnected_S2_univ.nonempty hcont.continuousOn
  refine ⟨p, fun hint => ?_⟩
  let H : Set E3 := {x : E3 | inner ℝ x e₀ ≤ inner ℝ (F_B p) e₀}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change inner ℝ x e₀ ≤ inner ℝ (F_B p) e₀ at hx
    change inner ℝ y e₀ ≤ inner ℝ (F_B p) e₀ at hy
    change inner ℝ (a • x + b • y) e₀ ≤ inner ℝ (F_B p) e₀
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    calc a * inner ℝ x e₀ + b * inner ℝ y e₀
        ≤ a * inner ℝ (F_B p) e₀ + b * inner ℝ (F_B p) e₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * inner ℝ (F_B p) e₀ := by ring
      _ = inner ℝ (F_B p) e₀ := by rw [hab, one_mul]
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hsub : closedConvexHull ℝ (Set.range F_B) ⊆ H :=
    closedConvexHull_min (by rintro _ ⟨q, rfl⟩; exact hp_max (Set.mem_univ q)) hH_conv hH_closed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (F_B p) hint
  have hmem : F_B p + (ε / 2) • e₀ ∈ closedConvexHull ℝ (Set.range F_B) := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hle : inner ℝ (F_B p + (ε / 2) • e₀) e₀ ≤ inner ℝ (F_B p) e₀ := hsub hmem
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm] at hle
  simp at hle
  linarith

private lemma eq_const_of_mfderiv_eq_zero_on_isOpen_isPreconnected
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G)
    {W : Set S2} (hW_open : IsOpen W) (hW_conn : IsPreconnected W)
    (hderiv : ∀ p ∈ W, mfderiv (𝓡 2) 𝓘(ℝ, E3) G p = 0)
    {p₀ p : S2} (hp₀ : p₀ ∈ W) (hp : p ∈ W) :
    G p = G p₀ := by
  let S : Set S2 := {q : S2 | G q = G p₀}
  have hS_closed : IsClosed S := isClosed_eq hG.continuous continuous_const
  have hWS_open : IsOpen (W ∩ S) := by
    rw [isOpen_iff_mem_nhds]
    intro q ⟨hqW, hqS⟩
    let e := extChartAt (𝓡 2) q
    let y₀ : E2 := e q
    have hq_src : q ∈ e.source := mem_extChartAt_source q
    have hy₀ : y₀ ∈ e.target := e.map_source hq_src
    have hV_open : IsOpen (e.target ∩ e.symm ⁻¹' W) :=
      (continuousOn_extChartAt_symm q).isOpen_inter_preimage (isOpen_extChartAt_target q) hW_open
    have hy₀_V : y₀ ∈ e.target ∩ e.symm ⁻¹' W := by
      refine ⟨hy₀, ?_⟩
      dsimp only [y₀]
      rw [Set.mem_preimage, e.left_inv hq_src]
      exact hqW
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀_V
    have hball_open : IsOpen (Metric.ball y₀ r) := Metric.isOpen_ball
    have hball_conn : IsPreconnected (Metric.ball y₀ r) := (convex_ball y₀ r).isPreconnected
    have hG_diff : ∀ y ∈ Metric.ball y₀ r, DifferentiableAt ℝ (G ∘ e.symm) y := fun y hy =>
      (contDiffAt_comp_extChartAt_symm_E3 hG q (hr_sub hy).1).differentiableAt (by simp)
    have hG_fderiv0 : ∀ y ∈ Metric.ball y₀ r, fderiv ℝ (G ∘ e.symm) y = 0 := by
      intro y hy
      apply ContinuousLinearMap.ext
      intro u
      rw [fderiv_comp_extChartAt_symm_E3 hG q (hr_sub hy).1 u]
      have hq'W : e.symm y ∈ W := (hr_sub hy).2
      rw [hderiv (e.symm y) hq'W]
      rfl
    have hconst : ∀ y ∈ Metric.ball y₀ r, (G ∘ e.symm) y = (G ∘ e.symm) y₀ := fun y hy =>
      hball_open.is_const_of_fderiv_eq_zero hball_conn
        (fun z hz => (hG_diff z hz).differentiableWithinAt)
        (fun _ hy => hG_fderiv0 _ hy) hy (Metric.mem_ball_self hr_pos)
    have hU_open : IsOpen (e.source ∩ e ⁻¹' Metric.ball y₀ r) :=
      (continuousOn_extChartAt q).isOpen_inter_preimage (isOpen_extChartAt_source q) hball_open
    have hq_U : q ∈ e.source ∩ e ⁻¹' Metric.ball y₀ r :=
      ⟨hq_src, Metric.mem_ball_self (x := y₀) hr_pos⟩
    refine Filter.mem_of_superset (hU_open.mem_nhds hq_U) fun z hz => ?_
    have hz_ball : e z ∈ Metric.ball y₀ r := hz.2
    have hze : e.symm (e z) = z := e.left_inv hz.1
    refine ⟨?_, ?_⟩
    · have := (hr_sub hz_ball).2
      rwa [Set.mem_preimage, hze] at this
    · change G z = G p₀
      have h1 := hconst (e z) hz_ball
      dsimp only [Function.comp_apply, y₀] at h1
      rw [hze, e.left_inv hq_src] at h1
      exact h1.trans hqS
  have hW_sub : W ⊆ (W ∩ S) ∪ (W ∩ Sᶜ) := fun q hq => by
    by_cases h : q ∈ S
    · exact Or.inl ⟨hq, h⟩
    · exact Or.inr ⟨hq, h⟩
  have hdisj : W ∩ (W ∩ S) ∩ (W ∩ Sᶜ) = ∅ := by
    ext q; simp; tauto
  have hne1 : (W ∩ (W ∩ S)).Nonempty := ⟨p₀, hp₀, hp₀, rfl⟩
  have hcomp_open : IsOpen (W ∩ Sᶜ) := hW_open.inter hS_closed.isOpen_compl
  have hsub_all : W ⊆ W ∩ S := by
    by_contra hnot
    have hne2 : (W ∩ (W ∩ Sᶜ)).Nonempty := by
      rw [Set.not_subset] at hnot
      rcases hnot with ⟨q, hqW, hqnot⟩
      refine ⟨q, hqW, hqW, fun hqS => hqnot ⟨hqW, hqS⟩⟩
    obtain ⟨q, hqW, hq1, hq2⟩ := hW_conn (W ∩ S) (W ∩ Sᶜ) hWS_open hcomp_open hW_sub hne1 hne2
    exact hq2.2 hq1.2
  exact (hsub_all hp).2

end Section1_Basic

section Section2_TraceAndRank

private noncomputable def trB
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (p : S2) : ℝ :=
  (endomInChart B p (extChartAt (𝓡 2) p p)).trace

private noncomputable def chartBasis (p : S2) {y : E2}
    (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    Module.Basis (Fin 2) ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  let e := extChartAt (𝓡 2) p
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd := mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
  have hcomp1 : dFwd.comp dInv = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) :=
    mfderiv_extChartAt_comp_symm p hy
  have hcomp2 : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) (e.symm y)) :=
    mfderiv_extChartAt_symm_comp p hy
  let equiv : E2 ≃ₗ[ℝ] TangentSpace (𝓡 2) (e.symm y) :=
    { toFun := dInv
      map_add' := map_add dInv
      map_smul' := map_smul dInv
      invFun := dFwd
      left_inv := fun v => congr_arg (fun f => f v) hcomp1
      right_inv := fun v => congr_arg (fun f => f v) hcomp2 }
  exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map equiv

private lemma endomInChart_eq_toMatrix
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    endomInChart B p y =
      LinearMap.toMatrix (chartBasis p hy) (chartBasis p hy)
        (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  ext k j
  simp only [endomInChart, LinearMap.toMatrix_apply, Matrix.of_apply, chartBasis,
    Module.Basis.map_apply, Module.Basis.map_repr, LinearEquiv.trans_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    basisVec2, ContinuousLinearMap.coe_coe]
  rfl

private lemma endomInChart_trace_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).trace =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y))
        (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, ← LinearMap.trace_eq_matrix_trace ℝ (chartBasis p hy)]

private lemma endomInChart_det_eq
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p).target) :
    (endomInChart B p y).det =
      LinearMap.det (B ((extChartAt (𝓡 2) p).symm y)).toLinearMap := by
  rw [endomInChart_eq_toMatrix B p hy, LinearMap.det_toMatrix]

private lemma trace_endom_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q₁ q₂ : S2} (h : q₁ = q₂) :
    LinearMap.trace ℝ (TangentSpace (𝓡 2) q₁) (B q₁).toLinearMap =
      LinearMap.trace ℝ (TangentSpace (𝓡 2) q₂) (B q₂).toLinearMap := by
  subst h; rfl

private lemma det_endom_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    {q₁ q₂ : S2} (h : q₁ = q₂) :
    LinearMap.det (B q₁).toLinearMap = LinearMap.det (B q₂).toLinearMap := by
  subst h; rfl

private lemma continuous_trB_of_isC2
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hC2 : IsC2Endom B) :
    Continuous (trB B) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  have hopen : (extChartAt (𝓡 2) p₀).source ∈ 𝓝 p₀ := extChartAt_source_mem_nhds p₀
  have hcont_chart : ContinuousAt (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace) p₀ := by
    have h00 : ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0) p₀ := by
      have h1 : ContinuousOn (fun y => endomInChart B p₀ y 0 0) (extChartAt (𝓡 2) p₀).target :=
        (hC2 p₀ 0 0).continuousOn
      have h2 : ContinuousAt (fun y => endomInChart B p₀ y 0 0) (extChartAt (𝓡 2) p₀ p₀) :=
        h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
          ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
      exact h2.comp (continuousAt_extChartAt p₀)
    have h11 : ContinuousAt (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1) p₀ := by
      have h1 : ContinuousOn (fun y => endomInChart B p₀ y 1 1) (extChartAt (𝓡 2) p₀).target :=
        (hC2 p₀ 1 1).continuousOn
      have h2 : ContinuousAt (fun y => endomInChart B p₀ y 1 1) (extChartAt (𝓡 2) p₀ p₀) :=
        h1.continuousAt ((isOpen_extChartAt_target p₀).mem_nhds
          ((extChartAt (𝓡 2) p₀).map_source (mem_extChartAt_source p₀)))
      exact h2.comp (continuousAt_extChartAt p₀)
    have heq : (fun q : S2 => (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace) =
        (fun q : S2 => endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 0 0 +
          endomInChart B p₀ (extChartAt (𝓡 2) p₀ q) 1 1) := by
      ext q; exact Matrix.trace_fin_two _
    rw [heq]
    exact h00.add h11
  refine hcont_chart.congr ?_
  filter_upwards [hopen] with q hq
  have h1 := endomInChart_trace_eq B p₀ ((extChartAt (𝓡 2) p₀).map_source hq)
  have h2 := endomInChart_trace_eq B q ((extChartAt (𝓡 2) q).map_source (mem_extChartAt_source q))
  have hs1 : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q := (extChartAt (𝓡 2) p₀).left_inv hq
  have hs2 : (extChartAt (𝓡 2) q).symm (extChartAt (𝓡 2) q q) = q :=
    (extChartAt (𝓡 2) q).left_inv (mem_extChartAt_source q)
  show (endomInChart B p₀ (extChartAt (𝓡 2) p₀ q)).trace = trB B q
  unfold trB
  rw [h1, h2, trace_endom_congr B hs1, trace_endom_congr B hs2]

private lemma finrank_tangentSpace_S2 (p : S2) :
    Module.finrank ℝ (TangentSpace (𝓡 2) p) = 2 := by
  show Module.finrank ℝ E2 = 2
  simp [E2]

private noncomputable def orthoBasisAt
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (p : S2) :
    OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) p) :=
  letI : FiniteDimensional ℝ (TangentSpace (𝓡 2) p) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) p)).reindex (finCongr (finrank_tangentSpace_S2 p))

private lemma orthoMatrix_entry_eq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] {p : S2}
    (T : TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p) (i j : Fin 2) :
    LinearMap.toMatrix (orthoBasisAt p).toBasis (orthoBasisAt p).toBasis T.toLinearMap i j =
      inner ℝ (orthoBasisAt p i) (T (orthoBasisAt p j)) := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    ContinuousLinearMap.coe_coe]

private lemma cayley_hamilton_det_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (p : S2)
    (hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0) :
    ∀ v : TangentSpace (𝓡 2) p, B p (B p v) = (trB B p) • B p v := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have htr : trB B p = M.trace := by
    unfold trB
    rw [endomInChart_trace_eq B p hy, trace_endom_congr B hsymm,
      LinearMap.trace_eq_matrix_trace ℝ ob.toBasis]
  have hdetM : M.det = 0 := by
    rw [← hdet, endomInChart_det_eq B p hy, det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  rw [Matrix.det_fin_two] at hdetM
  have hMsq : M * M = M.trace • M := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Matrix.trace_fin_two]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith
  have htoMat_comp : LinearMap.toMatrix ob.toBasis ob.toBasis
      ((B p).toLinearMap.comp (B p).toLinearMap) = M * M :=
    LinearMap.toMatrix_comp ob.toBasis ob.toBasis ob.toBasis (B p).toLinearMap (B p).toLinearMap
  have htoMat_smul : LinearMap.toMatrix ob.toBasis ob.toBasis
      (M.trace • (B p).toLinearMap) = M.trace • M :=
    map_smul _ M.trace (B p).toLinearMap
  have hlm_eq : (B p).toLinearMap.comp (B p).toLinearMap = M.trace • (B p).toLinearMap :=
    (LinearMap.toMatrix ob.toBasis ob.toBasis).injective (htoMat_comp.trans (hMsq.trans htoMat_smul.symm))
  intro v
  rw [htr]
  exact congr_arg (fun L => L v) hlm_eq

private lemma endom_eq_zero_of_det_zero_tr_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    (hSA : IsSelfAdjointEndom B) (p : S2)
    (hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    (htr : trB B p = 0) :
    B p = 0 := by
  ext v
  have hsq := cayley_hamilton_det_zero p hdet v
  rw [htr, zero_smul] at hsq
  have hnorm : inner ℝ (B p v) (B p v) = 0 := by
    rw [← hSA p (B p v) v, hsq, inner_zero_left]
  exact inner_self_eq_zero.mp hnorm

private lemma inv_trB_eq_inner_div_norm_sq
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hSA : IsSelfAdjointEndom B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (p : S2)
    (hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    (v : TangentSpace (𝓡 2) p)
    (vF vN : E3)
    (hvF : vF = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v)
    (hvN : vN = mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v)
    (hdN_ne : vN ≠ 0) :
    (trB B p)⁻¹ = inner ℝ vF vN / ‖vN‖ ^ 2 := by
  have hsq : B p (B p v) = trB B p • B p v := cayley_hamilton_det_zero p hdet v
  have hvN' : vN = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v) := hvN.trans (hWeing p v)
  have hnorm_sq : ‖vN‖ ^ 2 = trB B p * inner ℝ vF vN := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : inner ℝ vN vN = inner ℝ (B p v) (B p v) := by
      rw [hvN']; exact hF_iso p (B p v) (B p v)
    have h2 : inner ℝ vF vN = inner ℝ v (B p v) := by
      rw [hvF, hvN']; exact hF_iso p v (B p v)
    rw [h1, h2, ← hSA p (B p v) v, hsq, inner_smul_left]
    simp only [conj_trivial]
    rw [real_inner_comm]
  have hden_ne : ‖vN‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr hdN_ne)
  have htr_ne : trB B p ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hnorm_sq; exact hden_ne hnorm_sq
  rw [eq_div_iff hden_ne, hnorm_sq]
  field_simp [htr_ne]

private lemma dN_rank_le_one_of_det_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (p : S2)
    (hdet : (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    (v₀ v₁ : TangentSpace (𝓡 2) p)
    (w₀ w₁ : E3)
    (hw₀ : w₀ = mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v₀)
    (hw₁ : w₁ = mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v₁)
    (hdN1_ne : w₁ ≠ 0) :
    ∃ c : ℝ, w₀ = c • w₁ := by
  have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
    (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
  have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
    (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
  set ob := orthoBasisAt p
  set M := LinearMap.toMatrix ob.toBasis ob.toBasis (B p).toLinearMap
  have hdetM : M.det = 0 := by
    rw [← hdet, endomInChart_det_eq B p hy, det_endom_congr B hsymm,
      ← LinearMap.det_toMatrix ob.toBasis]
  rw [Matrix.det_fin_two] at hdetM
  have hBv1_ne : B p v₁ ≠ 0 := by
    intro h0; apply hdN1_ne; rw [hw₁, hWeing p v₁, h0, map_zero]; rfl
  let x : Fin 2 → ℝ := fun i => ob.repr (B p v₀) i
  let y : Fin 2 → ℝ := fun i => ob.repr (B p v₁) i
  have hxy : x 0 * y 1 = x 1 * y 0 := by
    have hx : ∀ i : Fin 2, x i = M i 0 * ob.repr v₀ 0 + M i 1 * ob.repr v₀ 1 := by
      intro i
      have h1 := LinearMap.toMatrix_mulVec_repr ob.toBasis ob.toBasis (B p).toLinearMap v₀
      have h2 := congr_fun h1 i
      simpa [x, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        OrthonormalBasis.coe_toBasis_repr_apply] using h2.symm
    have hy' : ∀ i : Fin 2, y i = M i 0 * ob.repr v₁ 0 + M i 1 * ob.repr v₁ 1 := by
      intro i
      have h1 := LinearMap.toMatrix_mulVec_repr ob.toBasis ob.toBasis (B p).toLinearMap v₁
      have h2 := congr_fun h1 i
      simpa [y, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        OrthonormalBasis.coe_toBasis_repr_apply] using h2.symm
    rw [hx 0, hx 1, hy' 0, hy' 1]
    have hfac :
        (M 0 0 * ob.repr v₀ 0 + M 0 1 * ob.repr v₀ 1) *
          (M 1 0 * ob.repr v₁ 0 + M 1 1 * ob.repr v₁ 1) -
        (M 1 0 * ob.repr v₀ 0 + M 1 1 * ob.repr v₀ 1) *
          (M 0 0 * ob.repr v₁ 0 + M 0 1 * ob.repr v₁ 1) =
        (M 0 0 * M 1 1 - M 0 1 * M 1 0) *
          (ob.repr v₀ 0 * ob.repr v₁ 1 - ob.repr v₀ 1 * ob.repr v₁ 0) := by ring
    rw [hdetM, zero_mul] at hfac
    linarith
  have hy_ne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hBv1_ne
    apply ob.repr.injective
    ext i; fin_cases i
    · simpa [y] using hboth.1
    · simpa [y] using hboth.2
  have hB_dep : ∃ c : ℝ, B p v₀ = c • B p v₁ := by
    rcases hy_ne with h0 | h1
    · refine ⟨x 0 / y 0, ?_⟩
      apply ob.repr.injective
      ext i; fin_cases i
      · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        change x 0 = x 0 / y 0 * y 0
        field_simp [h0]
      · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        change x 1 = x 0 / y 0 * y 1
        field_simp [h0]
        linarith
    · refine ⟨x 1 / y 1, ?_⟩
      apply ob.repr.injective
      ext i; fin_cases i
      · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        change x 0 = x 1 / y 1 * y 0
        field_simp [h1]
        linarith
      · simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
        change x 1 = x 1 / y 1 * y 1
        field_simp [h1]
  rcases hB_dep with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  rw [hw₀, hw₁]
  change mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v₀ = c • mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v₁
  rw [hWeing p v₀, hWeing p v₁, hc]
  exact map_smul _ c _

private lemma exists_dN_ne_zero_of_tr_ne_zero
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (p : S2) (htr : trB B p ≠ 0) :
    ∃ v : TangentSpace (𝓡 2) p, mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v ≠ 0 := by
  by_contra hall
  push Not at hall
  have hB0 : B p = 0 := by
    ext v
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v) = 0 := by
      rw [← hWeing p v]; exact hall v
    have hnorm : inner ℝ (B p v) (B p v) = 0 := by
      rw [← hF_iso p (B p v) (B p v), h1, inner_zero_left]
    exact inner_self_eq_zero.mp hnorm
  have htr0 : trB B p = 0 := by
    have hy : extChartAt (𝓡 2) p p ∈ (extChartAt (𝓡 2) p).target :=
      (extChartAt (𝓡 2) p).map_source (mem_extChartAt_source p)
    have hsymm : (extChartAt (𝓡 2) p).symm (extChartAt (𝓡 2) p p) = p :=
      (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
    unfold trB
    rw [endomInChart_trace_eq B p hy, trace_endom_congr B hsymm, hB0]
    simp
  exact htr htr0

end Section2_TraceAndRank

section Section3_GlobalLipschitz

private lemma fderiv_comp_extChartAt_symm_mfderiv_E3
    {G : S2 → E3} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G) (p₀ q : S2)
    (hq : q ∈ (extChartAt (𝓡 2) p₀).source) (v : TangentSpace (𝓡 2) q) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀ q)
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀) q v) =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G q v := by
  let e := extChartAt (𝓡 2) p₀
  have hy : e q ∈ e.target := e.map_source hq
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (G ∘ e.symm) (e q) :=
    (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_comp_extChartAt_symm_E3 hG p₀ hy)).mdifferentiableAt
      (by simp)
  have hq_chart : q ∈ (chartAt E2 p₀).source := by
    simpa [extChartAt_source] using hq
  have h2 : MDifferentiableAt (𝓡 2) (𝓡 2) e q :=
    (contMDiffAt_extChartAt' (I := 𝓡 2) (n := (1 : ℕ∞)) hq_chart).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓘(ℝ, E3)) q h1 h2
  have hev : (G ∘ e.symm) ∘ e =ᶠ[𝓝 q] G := by
    filter_upwards [(isOpen_extChartAt_source p₀).mem_nhds hq] with x hx
    exact congr_arg G (e.left_inv hx)
  have heq : mfderiv (𝓡 2) 𝓘(ℝ, E3) ((G ∘ e.symm) ∘ e) q = mfderiv (𝓡 2) 𝓘(ℝ, E3) G q :=
    hev.mfderiv_eq
  have hval := congr_arg (fun T => T v) (heq.symm.trans hcomp)
  simp only [mfderiv_eq_fderiv] at hval
  exact hval.symm

private lemma exists_global_lipschitz_const
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F_B : S2 → E3}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v) :
    ∃ L : ℝ, 0 ≤ L ∧
      ∀ (p : S2) (v : TangentSpace (𝓡 2) p) (w : E3),
        w = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p v → ‖w‖ ≤ L * ‖v‖ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hcoe_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  have hloc : ∀ p₀ : S2, ∃ (V : Set S2) (C : ℝ), IsOpen V ∧ p₀ ∈ V ∧ 0 ≤ C ∧
      ∀ q ∈ V, ∀ (v : TangentSpace (𝓡 2) q) (w : E3),
        w = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q v → ‖w‖ ≤ C * ‖v‖ := by
    intro p₀
    let e := extChartAt (𝓡 2) p₀
    let y₀ : E2 := e p₀
    have hp₀_src : p₀ ∈ e.source := mem_extChartAt_source p₀
    have hy₀ : y₀ ∈ e.target := e.map_source hp₀_src
    let LF : E2 → (E2 →L[ℝ] E3) := fderiv ℝ (F_B ∘ e.symm)
    let Lι : E2 → (E2 →L[ℝ] E3) := fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm)
    have hLF_cont : ContinuousAt LF y₀ :=
      (contDiffAt_comp_extChartAt_symm_E3 hF_c1 p₀ hy₀).continuousAt_fderiv (by simp)
    have hLι_cont : ContinuousAt Lι y₀ :=
      (contDiffAt_comp_extChartAt_symm_E3 hcoe_c1 p₀ hy₀).continuousAt_fderiv (by simp)
    -- LF y₀ is injective, hence bounded below on unit sphere of E2
    have hLF0_inj : Function.Injective (LF y₀) := by
      intro u₁ u₂ h
      let v : TangentSpace (𝓡 2) p₀ := u₁ - u₂
      have h0 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v = 0 := by
        rw [← fderiv_comp_extChartAt_symm_self_E3 hF_c1 p₀ v]
        change LF y₀ (u₁ - u₂) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr h
      have hnorm : inner ℝ v v = 0 := by
        rw [← hF_iso p₀ v v, h0, inner_zero_left]
      have hv0 : v = 0 := inner_self_eq_zero.mp hnorm
      exact sub_eq_zero.mp hv0
    have hS1_comp : IsCompact (Metric.sphere (0 : E2) 1) := isCompact_sphere 0 1
    have hS1_ne : (Metric.sphere (0 : E2) 1).Nonempty := by
      refine ⟨basisVec2 0, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right]
      simp [basisVec2]
    obtain ⟨u_min, hu_mem, hu_min⟩ :=
      hS1_comp.exists_isMinOn hS1_ne (LF y₀).continuous.norm.continuousOn
    let c₀ : ℝ := ‖LF y₀ u_min‖
    have hc₀_pos : 0 < c₀ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hu0 : u_min = 0 := hLF0_inj (h0.trans (map_zero (LF y₀)).symm)
      rw [Metric.mem_sphere, dist_zero_right, hu0, norm_zero] at hu_mem
      norm_num at hu_mem
    have hLF0_low : ∀ u : E2, c₀ * ‖u‖ ≤ ‖LF y₀ u‖ := by
      intro u
      by_cases hu : u = 0
      · simp [hu]
      · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
        have hmem : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : E2) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ hnorm_pos.ne'
        have hle : c₀ ≤ ‖LF y₀ (‖u‖⁻¹ • u)‖ := hu_min hmem
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hle
        calc c₀ * ‖u‖ ≤ (‖u‖⁻¹ * ‖LF y₀ u‖) * ‖u‖ :=
              mul_le_mul_of_nonneg_right hle hnorm_pos.le
          _ = ‖LF y₀ u‖ := by field_simp [hnorm_pos.ne']
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hLF_cont (c₀ / 2) (by linarith)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hLι_cont 1 zero_lt_one
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.isOpen_iff.mp (isOpen_extChartAt_target p₀) y₀ hy₀
    let δW : ℝ := min (min δ₁ δ₂) δ₃
    have hδW_pos : 0 < δW := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    let W : Set E2 := Metric.ball y₀ δW
    have hW_open : IsOpen W := Metric.isOpen_ball
    have hy₀_W : y₀ ∈ W := Metric.mem_ball_self hδW_pos
    have hW_sub : ∀ y ∈ W, ‖LF y - LF y₀‖ < c₀ / 2 ∧ ‖Lι y - Lι y₀‖ < 1 ∧ y ∈ e.target := by
      intro y hy
      have hy1 : dist y y₀ < δ₁ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_left _ _))
      have hy2 : dist y y₀ < δ₂ := lt_of_lt_of_le hy ((min_le_left _ _).trans (min_le_right _ _))
      have hy3 : y ∈ Metric.ball y₀ δ₃ :=
        Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hy) (min_le_right _ _))
      exact ⟨by simpa [dist_eq_norm] using hδ₁ hy1,
        by simpa [dist_eq_norm] using hδ₂ hy2, hδ₃ hy3⟩
    let V : Set S2 := e.source ∩ e ⁻¹' W
    have hV_open : IsOpen V := by
      have haux : IsOpen (e.source ∩ e ⁻¹' W) :=
        (continuousOn_extChartAt p₀).isOpen_inter_preimage (isOpen_extChartAt_source p₀) hW_open
      exact haux
    let C : ℝ := (‖Lι y₀‖ + 1) / (c₀ / 2)
    have hC_nn : 0 ≤ C := by
      have hnum : 0 ≤ ‖Lι y₀‖ + 1 := by positivity
      have hden : 0 < c₀ / 2 := by linarith
      exact div_nonneg hnum hden.le
    refine ⟨V, C, hV_open, ⟨hp₀_src, hy₀_W⟩, hC_nn, fun q hq v w hw => ?_⟩
    have hq_src : q ∈ e.source := hq.1
    have hyeq : e.symm (e q) = q := e.left_inv hq_src
    have hyW : e q ∈ W := hq.2
    have hprop := hW_sub (e q) hyW
    have hLF_close : ‖LF (e q) - LF y₀‖ < c₀ / 2 := hprop.1
    have hLι_close : ‖Lι (e q) - Lι y₀‖ < 1 := hprop.2.1
    have hy_tgt : e q ∈ e.target := hprop.2.2
    let u : E2 := mfderiv (𝓡 2) (𝓡 2) e q v
    have hLF_val : LF (e q) u = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B q v :=
      fderiv_comp_extChartAt_symm_mfderiv_E3 hF_c1 p₀ q hq_src v
    have hLι_val : Lι (e q) u = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) q v :=
      fderiv_comp_extChartAt_symm_mfderiv_E3 hcoe_c1 p₀ q hq_src v
    have hv_norm : ‖v‖ = ‖LF (e q) u‖ := by
      have h1 : ‖LF (e q) u‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hLF_val]
        exact hF_iso q v v
      nlinarith [norm_nonneg v, norm_nonneg (LF (e q) u)]
    have hLF_low : (c₀ / 2) * ‖u‖ ≤ ‖LF (e q) u‖ := by
      have hdiff_le : ‖LF (e q) u - LF y₀ u‖ ≤ ‖LF (e q) - LF y₀‖ * ‖u‖ :=
        (LF (e q) - LF y₀).le_opNorm u
      have htri : ‖LF y₀ u‖ - ‖LF (e q) u‖ ≤ ‖LF (e q) u - LF y₀ u‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      have h2' : ‖LF (e q) - LF y₀‖ * ‖u‖ ≤ (c₀ / 2) * ‖u‖ :=
        mul_le_mul_of_nonneg_right hLF_close.le (norm_nonneg u)
      linarith [hLF0_low u]
    have hLι_up : ‖Lι (e q) u‖ ≤ (‖Lι y₀‖ + 1) * ‖u‖ := by
      have htri : ‖Lι (e q)‖ ≤ ‖Lι y₀‖ + 1 := by
        have := norm_sub_norm_le (Lι (e q)) (Lι y₀)
        linarith
      exact ((Lι (e q)).le_opNorm u).trans (mul_le_mul_of_nonneg_right htri (norm_nonneg u))
    have hw_eq : w = Lι (e q) u := hw.trans hLι_val.symm
    rw [hw_eq, hv_norm]
    have hden : 0 < c₀ / 2 := by linarith
    calc ‖Lι (e q) u‖ ≤ (‖Lι y₀‖ + 1) * ‖u‖ := hLι_up
      _ = C * ((c₀ / 2) * ‖u‖) := by dsimp only [C]; field_simp [hden.ne']
      _ ≤ C * ‖LF (e q) u‖ := mul_le_mul_of_nonneg_left hLF_low hC_nn
  choose V C hV_open hV_mem hC_nn hV_bound using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open
    (fun p _ => Set.mem_iUnion.mpr ⟨p, hV_mem p⟩)
  let L : ℝ := t.sup' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    obtain ⟨p₀, -⟩ := isConnected_S2_univ.nonempty
    have := ht (Set.mem_univ p₀)
    simp [hemp] at this) C
  have hL_nn : 0 ≤ L := by
    obtain ⟨p₀, -⟩ := isConnected_S2_univ.nonempty
    have hp₀ := ht (Set.mem_univ p₀)
    simp only [Set.mem_iUnion] at hp₀
    rcases hp₀ with ⟨q, hqt, -⟩
    exact (hC_nn q).trans (Finset.le_sup' C hqt)
  refine ⟨L, hL_nn, fun p v w hw => ?_⟩
  have hp := ht (Set.mem_univ p)
  simp only [Set.mem_iUnion] at hp
  rcases hp with ⟨q, hqt, hpq⟩
  calc ‖w‖
      ≤ C q * ‖v‖ := hV_bound q p hpq v w hw
    _ ≤ L * ‖v‖ := mul_le_mul_of_nonneg_right (Finset.le_sup' C hqt) (norm_nonneg v)

end Section3_GlobalLipschitz

section Section4_LocalRuling

private lemma fderiv_apply_deriv_eq_snd
    {X : E2 → E3} {z : E2} (hX : ContDiffAt ℝ 2 X z) (u v : E2) :
    HasDerivAt (fun t : ℝ => fderiv ℝ X (z + t • u) v)
      (fderiv ℝ (fderiv ℝ X) z u v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ => z + t • u) u 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
    rwa [one_smul] at h
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ X) z :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ X (z + t • u))
      (fderiv ℝ (fderiv ℝ X) z u) 0 := by
    have h1 : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) z) (z + (0 : ℝ) • u) := by
      simpa using hfd_diff.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hγ
  have heval := hcomp.clm_apply (hasDerivAt_const (0 : ℝ) v)
  simpa using heval

private lemma local_flat_chart_of_mem_U1
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hB_c2 : IsC2Endom B)
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F_B)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    {p₀ : S2}
    (hp₀_int : F_B p₀ ∈ interior (closedConvexHull ℝ (Set.range F_B)))
    (hp₀_tr : trB B p₀ ≠ 0) :
    ∃ (r₀ : ℝ) (hΨ : OpenPartialHomeomorph E2 E2) (a : E3),
      0 < r₀ ∧
      hΨ.symm 0 = extChartAt (𝓡 2) p₀ p₀ ∧
      (∀ z : E2, |z 0| < r₀ → |z 1| < r₀ →
        ContDiffAt ℝ 2 hΨ.symm z ∧
        z ∈ hΨ.target ∧
        hΨ.symm z ∈ (extChartAt (𝓡 2) p₀).target ∧
        F_B ((extChartAt (𝓡 2) p₀).symm (hΨ.symm z)) ∈ interior (closedConvexHull ℝ (Set.range F_B)) ∧
        trB B ((extChartAt (𝓡 2) p₀).symm (hΨ.symm z)) ≠ 0 ∧
        inner ℝ (N_B ((extChartAt (𝓡 2) p₀).symm (hΨ.symm z))) a = inner ℝ (N_B p₀) a + z 1 ∧
        fderiv ℝ hΨ.symm z (basisVec2 0) ≠ 0) := by
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  let K_B : Set E3 := closedConvexHull ℝ (Set.range F_B)
  let U₁ : Set S2 := F_B ⁻¹' interior K_B ∩ {q : S2 | trB B q ≠ 0}
  have hU₁_open : IsOpen U₁ :=
    (isOpen_interior.preimage hF_c1.continuous).inter
      (isOpen_ne.preimage (continuous_trB_of_isC2 hB_c2))
  let e := extChartAt (𝓡 2) p₀
  let y₀ : E2 := e p₀
  have hp₀_src : p₀ ∈ e.source := mem_extChartAt_source p₀
  have hy₀_tgt : y₀ ∈ e.target := e.map_source hp₀_src
  have hsymm_y₀ : e.symm y₀ = p₀ := e.left_inv hp₀_src
  let g : E2 → E3 := N_B ∘ e.symm
  have hg_c2_y₀ : ContDiffAt ℝ 2 g y₀ := contDiffAt_comp_extChartAt_symm_E3 hN_c2 p₀ hy₀_tgt
  obtain ⟨v_nz, hv_nz⟩ := exists_dN_ne_zero_of_tr_ne_zero hF_iso hWeing p₀ hp₀_tr
  let w₀ : E2 := v_nz
  have hdg_ne : fderiv ℝ g y₀ w₀ ≠ 0 := by
    rwa [fderiv_comp_extChartAt_symm_self_E3 hN_c1 p₀ v_nz]
  let a : E3 := ‖fderiv ℝ g y₀ w₀‖⁻¹ • fderiv ℝ g y₀ w₀
  let φ : E2 → ℝ := fun y => inner ℝ a (g y)
  have hφ_c2 : ContDiffAt ℝ 2 φ y₀ :=
    ((innerSL ℝ a).contDiff (n := (2 : ℕ∞))).contDiffAt.comp y₀ hg_c2_y₀
  let dφ₀ : E2 →L[ℝ] ℝ := (innerSL ℝ a).comp (fderiv ℝ g y₀)
  have hφ_fderiv : HasFDerivAt φ dφ₀ y₀ :=
    (innerSL ℝ a).hasFDerivAt.comp y₀ ((hg_c2_y₀.differentiableAt (by simp)).hasFDerivAt)
  have hdφ₀_w₀ : dφ₀ w₀ = ‖fderiv ℝ g y₀ w₀‖ := by
    simp only [dφ₀, ContinuousLinearMap.comp_apply, innerSL_apply_apply, a, inner_smul_left,
      real_inner_self_eq_norm_sq, conj_trivial]
    have hpos : 0 < ‖fderiv ℝ g y₀ w₀‖ := norm_pos_iff.mpr hdg_ne
    field_simp [hpos.ne']
  let c₀ : ℝ := dφ₀ (basisVec2 0)
  let c₁ : ℝ := dφ₀ (basisVec2 1)
  have hc_pos : 0 < c₀ ^ 2 + c₁ ^ 2 := by
    by_contra hle
    push Not at hle
    have hc0 : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
    have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
    have hw_sum : w₀ = w₀ 0 • basisVec2 0 + w₀ 1 • basisVec2 1 := by
      ext i; fin_cases i <;> simp [basisVec2]
    have h0 : dφ₀ w₀ = 0 := by
      conv_lhs => rw [hw_sum]
      rw [map_add, map_smul, map_smul]
      change w₀ 0 * c₀ + w₀ 1 * c₁ = 0
      rw [hc0, hc1]; ring
    rw [hdφ₀_w₀] at h0
    exact hdg_ne (norm_eq_zero.mp h0)
  let k₀ : E2 := (-c₁) • basisVec2 0 + c₀ • basisVec2 1
  let Ψ : E2 → E2 := fun y =>
    (inner ℝ k₀ (y - y₀)) • basisVec2 0 + (φ y - φ y₀) • basisVec2 1
  have hΨ_y₀ : Ψ y₀ = 0 := by simp [Ψ]
  have hΨ_c2 : ContDiffAt ℝ 2 Ψ y₀ := by
    have h1 : ContDiffAt ℝ 2 (fun y : E2 => inner ℝ k₀ (y - y₀)) y₀ :=
      contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
    have h2 : ContDiffAt ℝ 2 (fun y : E2 => φ y - φ y₀) y₀ :=
      hφ_c2.sub contDiffAt_const
    exact (h1.smul contDiffAt_const).add (h2.smul contDiffAt_const)
  let dΨ₀ : E2 →L[ℝ] E2 :=
    (innerSL ℝ k₀).smulRight (basisVec2 0) + dφ₀.smulRight (basisVec2 1)
  have hΨ_fderiv : HasFDerivAt Ψ dΨ₀ y₀ := by
    have h1 : HasFDerivAt (fun y : E2 => inner ℝ k₀ (y - y₀)) (innerSL ℝ k₀) y₀ := by
      have ha : HasFDerivAt (fun y : E2 => y - y₀) (ContinuousLinearMap.id ℝ E2) y₀ :=
        (hasFDerivAt_id y₀).sub_const y₀
      have hb := (innerSL ℝ k₀).hasFDerivAt.comp y₀ ha
      simpa only [Function.comp_def, innerSL_apply_apply, ContinuousLinearMap.comp_id] using hb
    have h2 : HasFDerivAt (fun y : E2 => φ y - φ y₀) dφ₀ y₀ :=
      hφ_fderiv.sub_const (φ y₀)
    exact (h1.smul_const (basisVec2 0)).add (h2.smul_const (basisVec2 1))
  have hdΨ₀_inj : Function.Injective dΨ₀.toLinearMap := by
    intro v₁ v₂ h
    have h0 : dΨ₀ (v₁ - v₂) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    let v : E2 := v₁ - v₂
    have hv_sum : v = v 0 • basisVec2 0 + v 1 • basisVec2 1 := by
      ext i; fin_cases i <;> simp [basisVec2]
    have hcoord0 : inner ℝ k₀ v = 0 := by
      have h := congr_arg (fun z : E2 => z 0) h0
      simp [dΨ₀, basisVec2] at h
      exact h
    have hcoord1 : dφ₀ v = 0 := by
      have h := congr_arg (fun z : E2 => z 1) h0
      simp [dΨ₀, basisVec2] at h
      rwa [← map_sub] at h
    have heq1 : -c₁ * v 0 + c₀ * v 1 = 0 := by
      have h1 : inner ℝ k₀ v = -c₁ * v 0 + c₀ * v 1 := by
        dsimp only [k₀]
        rw [hv_sum, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
        simp [basisVec2, EuclideanSpace.inner_single_left]
      linarith
    have heq2 : c₀ * v 0 + c₁ * v 1 = 0 := by
      have h2 : dφ₀ v = c₀ * v 0 + c₁ * v 1 := by
        conv_lhs => rw [hv_sum]
        rw [map_add, map_smul, map_smul]
        change v 0 * c₀ + v 1 * c₁ = c₀ * v 0 + c₁ * v 1
        ring
      linarith
    have hv0 : v 0 = 0 := by
      have hmul : (c₀ ^ 2 + c₁ ^ 2) * v 0 = 0 := by linear_combination -c₁ * heq1 + c₀ * heq2
      exact (mul_eq_zero.mp hmul).resolve_left hc_pos.ne'
    have hv1 : v 1 = 0 := by
      have hmul : (c₀ ^ 2 + c₁ ^ 2) * v 1 = 0 := by linear_combination c₀ * heq1 + c₁ * heq2
      exact (mul_eq_zero.mp hmul).resolve_left hc_pos.ne'
    have hv_zero : v = 0 := by
      ext i; fin_cases i
      · exact hv0
      · exact hv1
    exact sub_eq_zero.mp hv_zero
  have hdΨ₀_bij : Function.Bijective dΨ₀.toLinearMap :=
    ⟨hdΨ₀_inj, LinearMap.injective_iff_surjective.mp hdΨ₀_inj⟩
  let eΨ : E2 ≃L[ℝ] E2 :=
    (LinearEquiv.ofBijective dΨ₀.toLinearMap hdΨ₀_bij).toContinuousLinearEquiv
  have heΨ_coe : (eΨ : E2 →L[ℝ] E2) = dΨ₀ := by ext x; rfl
  have hΨ_fderiv' : HasFDerivAt Ψ (eΨ : E2 →L[ℝ] E2) y₀ := by rwa [heΨ_coe]
  let hΨ : OpenPartialHomeomorph E2 E2 := hΨ_c2.toOpenPartialHomeomorph Ψ hΨ_fderiv' (by simp)
  have hy₀_src : y₀ ∈ hΨ.source := hΨ_c2.mem_toOpenPartialHomeomorph_source hΨ_fderiv' (by simp)
  have hΨ_coe : (hΨ : E2 → E2) = Ψ := hΨ_c2.toOpenPartialHomeomorph_coe hΨ_fderiv' (by simp)
  have h0_tgt : (0 : E2) ∈ hΨ.target := by
    rw [← hΨ_y₀, ← hΨ_coe]
    exact hΨ.map_source hy₀_src
  have hsymm_0 : hΨ.symm 0 = y₀ := by
    rw [← hΨ_y₀, ← hΨ_coe]
    exact hΨ.left_inv hy₀_src
  have hsymm_c2_0 : ContDiffAt ℝ 2 hΨ.symm 0 := by
    have h := hΨ_c2.to_localInverse hΨ_fderiv' (by simp)
    rw [hΨ_y₀] at h
    exact h
  have hev_c2 : ∀ᶠ z in 𝓝 (0 : E2), ContDiffAt ℝ 2 hΨ.symm z :=
    hsymm_c2_0.eventually (by simp)
  have hev_tgt : ∀ᶠ z in 𝓝 (0 : E2), z ∈ hΨ.target := hΨ.open_target.mem_nhds h0_tgt
  have hsymm_cont_0 : ContinuousAt hΨ.symm 0 := hsymm_c2_0.continuousAt
  have hev_etgt : ∀ᶠ z in 𝓝 (0 : E2), hΨ.symm z ∈ e.target := by
    have hmem : e.target ∈ 𝓝 (hΨ.symm 0) := by
      rw [hsymm_0]; exact (isOpen_extChartAt_target p₀).mem_nhds hy₀_tgt
    exact hsymm_cont_0.eventually hmem
  have hev_U1 : ∀ᶠ z in 𝓝 (0 : E2), e.symm (hΨ.symm z) ∈ U₁ := by
    have hcont : ContinuousAt (fun z => e.symm (hΨ.symm z)) 0 := by
      have he_cont : ContinuousAt e.symm (hΨ.symm 0) := by
        rw [hsymm_0]
        exact (continuousOn_extChartAt_symm p₀).continuousAt
          ((isOpen_extChartAt_target p₀).mem_nhds hy₀_tgt)
      exact he_cont.comp hsymm_cont_0
    have hmem : U₁ ∈ 𝓝 (e.symm (hΨ.symm 0)) := by
      rw [hsymm_0, hsymm_y₀]
      exact hU₁_open.mem_nhds ⟨hp₀_int, hp₀_tr⟩
    exact hcont.eventually hmem
  obtain ⟨r_ball, hr_ball_pos, hr_ball_sub⟩ :=
    Metric.mem_nhds_iff.mp (hev_c2.and (hev_tgt.and (hev_etgt.and hev_U1)))
  let r₀ : ℝ := r_ball / 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; linarith
  let Q : Set E2 := {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀}
  have hQ_open : IsOpen Q :=
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const)
  have hQ_sub_ball : Q ⊆ Metric.ball (0 : E2) r_ball := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    have h1 : (z 0) ^ 2 < r₀ ^ 2 := by
      have := hz.1; nlinarith [abs_nonneg (z 0), sq_abs (z 0)]
    have h2 : (z 1) ^ 2 < r₀ ^ 2 := by
      have := hz.2; nlinarith [abs_nonneg (z 1), sq_abs (z 1)]
    have hlt : ‖z‖ ^ 2 < r_ball ^ 2 := by
      dsimp only [r₀] at h1 h2; nlinarith
    nlinarith [norm_nonneg z]
  refine ⟨r₀, hΨ, a, hr₀_pos, hsymm_0, fun z hz0 hz1 => ?_⟩
  have hzQ : z ∈ Q := ⟨hz0, hz1⟩
  have hprop := hr_ball_sub (hQ_sub_ball hzQ)
  refine ⟨hprop.1, hprop.2.1, hprop.2.2.1, hprop.2.2.2.1, hprop.2.2.2.2, ?_, ?_⟩
  · have hinv : Ψ (hΨ.symm z) = z := by
      rw [← hΨ_coe]; exact hΨ.right_inv hprop.2.1
    have hcoord := congr_arg (fun w : E2 => w 1) hinv
    simp only [Ψ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec2] at hcoord
    simp at hcoord
    change inner ℝ a (N_B (e.symm (hΨ.symm z))) - inner ℝ a (N_B (e.symm y₀)) = z 1 at hcoord
    rw [hsymm_y₀, real_inner_comm (N_B (e.symm (hΨ.symm z))) a, real_inner_comm (N_B p₀) a] at hcoord
    linarith
  · intro hfd_symm0
    have hΨ_diff : DifferentiableAt ℝ Ψ (hΨ.symm z) := by
      have h1 : ContDiffAt ℝ 2 Ψ (hΨ.symm z) := by
        have hgc : ContDiffAt ℝ 2 g (hΨ.symm z) :=
          contDiffAt_comp_extChartAt_symm_E3 hN_c2 p₀ hprop.2.2.1
        have hφc : ContDiffAt ℝ 2 φ (hΨ.symm z) := contDiffAt_const.inner ℝ hgc
        have ha : ContDiffAt ℝ 2 (fun y : E2 => inner ℝ k₀ (y - y₀)) (hΨ.symm z) :=
          contDiffAt_const.inner ℝ (contDiffAt_id.sub contDiffAt_const)
        have hb : ContDiffAt ℝ 2 (fun y : E2 => φ y - φ y₀) (hΨ.symm z) :=
          hφc.sub contDiffAt_const
        exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)
      exact h1.differentiableAt (by simp)
    have hid : HasFDerivAt (Ψ ∘ hΨ.symm) ((fderiv ℝ Ψ (hΨ.symm z)).comp (fderiv ℝ hΨ.symm z)) z :=
      hΨ_diff.hasFDerivAt.comp z (hprop.1.differentiableAt (by simp)).hasFDerivAt
    have hev : (Ψ ∘ hΨ.symm) =ᶠ[𝓝 z] id := by
      filter_upwards [hQ_open.mem_nhds hzQ] with w hw
      change Ψ (hΨ.symm w) = w
      rw [← hΨ_coe]; exact hΨ.right_inv (hr_ball_sub (hQ_sub_ball hw)).2.1
    have heq_id := (hid.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id z)
    have hcontra := congr_arg (fun T => T (basisVec2 0)) heq_id
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hfd_symm0,
      map_zero] at hcontra
    have h00 := congr_arg (fun w : E2 => w 0) hcontra
    simp [basisVec2] at h00

private lemma developable_slice_line_and_linear_deriv
    {X : E2 → E3} {ν : ℝ → E3} {r₀ : ℝ}
    (hr₀_pos : 0 < r₀)
    (hX_c2 : ∀ z : E2, |z 0| < r₀ → |z 1| < r₀ → ContDiffAt ℝ 2 X z)
    (hν_c2 : ∀ t : ℝ, |t| < r₀ → ContDiffAt ℝ 2 ν t)
    (hX_orth : ∀ z : E2, |z 0| < r₀ → |z 1| < r₀ → ∀ v : E2, inner ℝ (fderiv ℝ X z v) (ν (z 1)) = 0)
    (hν0_norm : ‖ν 0‖ = 1)
    (hν'0_ne : deriv ν 0 ≠ 0)
    (hν0_orth_ν'0 : inner ℝ (ν 0) (deriv ν 0) = 0)
    (hd0X_ne : ∀ z : E2, |z 0| < r₀ → |z 1| < r₀ → fderiv ℝ X z (basisVec2 0) ≠ 0) :
    ∃ (u : E3) (ρ : ℝ → ℝ),
      ‖u‖ = 1 ∧
      inner ℝ u (ν 0) = 0 ∧
      ρ 0 = 0 ∧
      (∀ s : ℝ, |s| < r₀ → HasDerivAt ρ (inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) u) s) ∧
      (∀ s ∈ Set.Ioo (-r₀) r₀, 0 < deriv ρ s) ∧
      (∀ s : ℝ, |s| < r₀ → fderiv ℝ X (s • basisVec2 0) (basisVec2 0) = (deriv ρ s) • u) ∧
      (∀ s : ℝ, |s| < r₀ → X (s • basisVec2 0) = X 0 + ρ s • u) ∧
      (∀ s : ℝ, |s| < r₀ →
        inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 1)) (deriv ν 0) =
          inner ℝ (fderiv ℝ X 0 (basisVec2 1)) (deriv ν 0) - ρ s * inner ℝ u (deriv (deriv ν) 0)) := by
  let u : E3 := ‖fderiv ℝ X 0 (basisVec2 0)‖⁻¹ • fderiv ℝ X 0 (basisVec2 0)
  let ρ : ℝ → ℝ := fun s => inner ℝ (X (s • basisVec2 0) - X 0) u
  let Q : Set E2 := {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀}
  have hQ_open : IsOpen Q :=
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const)
  have h0_Q : (0 : E2) ∈ Q := by simp [Q, hr₀_pos]
  have hmem_Q : ∀ s t : ℝ, |s| < r₀ → |t| < r₀ → s • basisVec2 0 + t • basisVec2 1 ∈ Q := by
    intro s t hs ht
    refine ⟨?_, ?_⟩ <;> simp [basisVec2, hs, ht]
  have hd0X_orth_ν' : ∀ z ∈ Q, inner ℝ (fderiv ℝ X z (basisVec2 0)) (deriv ν (z 1)) = 0 := by
    intro z hz
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ X (z + t • basisVec2 1) (basisVec2 0))
        (fderiv ℝ (fderiv ℝ X) z (basisVec2 1) (basisVec2 0)) 0 :=
      fderiv_apply_deriv_eq_snd (hX_c2 z hz.1 hz.2) (basisVec2 1) (basisVec2 0)
    have hν_d : HasDerivAt (fun t : ℝ => ν (z 1 + t)) (deriv ν (z 1)) 0 := by
      have ha : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (z 1)
      have hν0 : HasDerivAt ν (deriv ν (z 1)) (z 1 + 0) := by
        rw [add_zero]
        exact ((hν_c2 (z 1) hz.2).differentiableAt (by simp)).hasDerivAt
      have hb : HasDerivAt (fun t : ℝ => ν (z 1 + t)) ((1 : ℝ) • deriv ν (z 1)) 0 :=
        hν0.scomp 0 ha
      rwa [one_smul] at hb
    have hprod1 := h1.inner ℝ hν_d
    have hev1 : (fun t : ℝ => inner ℝ (fderiv ℝ X (z + t • basisVec2 1) (basisVec2 0)) (ν (z 1 + t))) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      have hcont : ContinuousAt (fun t : ℝ => z + t • basisVec2 1) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • basisVec2 1 ∈ Q :=
        hcont.eventually (by simpa using hQ_open.mem_nhds hz)
      filter_upwards [hmem] with t ht
      have hc1 : (z + t • basisVec2 1) 1 = z 1 + t := by simp [basisVec2]
      have h := hX_orth (z + t • basisVec2 1) ht.1 ht.2 (basisVec2 0)
      rwa [hc1] at h
    have heq1 : inner ℝ (fderiv ℝ X z (basisVec2 0)) (deriv ν (z 1)) +
        inner ℝ (fderiv ℝ (fderiv ℝ X) z (basisVec2 1) (basisVec2 0)) (ν (z 1)) = 0 := by
      have hz0 := (hprod1.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      have hadd0 : z + (0 : ℝ) • basisVec2 1 = z := by rw [zero_smul, add_zero]
      rw [hadd0, add_zero] at hz0
      exact hz0
    have h2 : HasDerivAt (fun s : ℝ => fderiv ℝ X (z + s • basisVec2 0) (basisVec2 1))
        (fderiv ℝ (fderiv ℝ X) z (basisVec2 0) (basisVec2 1)) 0 :=
      fderiv_apply_deriv_eq_snd (hX_c2 z hz.1 hz.2) (basisVec2 0) (basisVec2 1)
    have hprod2 := h2.inner ℝ (hasDerivAt_const (0 : ℝ) (ν (z 1)))
    have hev2 : (fun s : ℝ => inner ℝ (fderiv ℝ X (z + s • basisVec2 0) (basisVec2 1)) (ν (z 1))) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      have hcont : ContinuousAt (fun s : ℝ => z + s • basisVec2 0) 0 :=
        continuousAt_const.add (continuousAt_id.smul continuousAt_const)
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), z + s • basisVec2 0 ∈ Q :=
        hcont.eventually (by simpa using hQ_open.mem_nhds hz)
      filter_upwards [hmem] with s hs
      have hc1 : (z + s • basisVec2 0) 1 = z 1 := by simp [basisVec2]
      have h := hX_orth (z + s • basisVec2 0) hs.1 hs.2 (basisVec2 1)
      rwa [hc1] at h
    have heq2 : inner ℝ (fderiv ℝ (fderiv ℝ X) z (basisVec2 0) (basisVec2 1)) (ν (z 1)) = 0 := by
      have hz0 := (hprod2.congr_of_eventuallyEq hev2.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
      rw [inner_zero_right, zero_add] at hz0
      exact hz0
    have hsymm : fderiv ℝ (fderiv ℝ X) z (basisVec2 1) (basisVec2 0) =
        fderiv ℝ (fderiv ℝ X) z (basisVec2 0) (basisVec2 1) :=
      (hX_c2 z hz.1 hz.2).isSymmSndFDerivAt (by simp) (basisVec2 1) (basisVec2 0)
    rw [hsymm, heq2, add_zero] at heq1
    exact heq1
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hd0X_ne 0 h0_Q.1 h0_Q.2))
  have hu_orth_ν0 : inner ℝ u (ν 0) = 0 := by
    dsimp only [u]
    rw [inner_smul_left]
    have h1 := hX_orth 0 h0_Q.1 h0_Q.2 (basisVec2 0)
    simp only [PiLp.zero_apply] at h1
    rw [h1, mul_zero]
  have hu_orth_ν'0 : inner ℝ u (deriv ν 0) = 0 := by
    dsimp only [u]
    rw [inner_smul_left]
    have h1 := hd0X_orth_ν' 0 h0_Q
    simp only [PiLp.zero_apply] at h1
    rw [h1, mul_zero]
  let e₂ : E3 := ‖deriv ν 0‖⁻¹ • deriv ν 0
  have he₂_norm : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hν'0_ne)
  have hd0X_par_u : ∀ s : ℝ, |s| < r₀ →
      fderiv ℝ X (s • basisVec2 0) (basisVec2 0) =
        (inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) u) • u := by
    intro s hs
    have hzQ : s • basisVec2 0 ∈ Q := by simpa using hmem_Q s 0 hs (by simpa using hr₀_pos)
    have hw1 : inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) (ν 0) = 0 := by
      have h1 := hX_orth (s • basisVec2 0) hzQ.1 hzQ.2 (basisVec2 0)
      have hc0 : (s • basisVec2 0) 1 = 0 := by simp [basisVec2]
      rwa [hc0] at h1
    have hw2 : inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) e₂ = 0 := by
      dsimp only [e₂]; rw [inner_smul_right]
      have h1 := hd0X_orth_ν' (s • basisVec2 0) hzQ
      have hc0 : (s • basisVec2 0) 1 = 0 := by simp [basisVec2]
      rw [hc0] at h1
      rw [h1, mul_zero]
    have h12 : inner ℝ (ν 0) e₂ = 0 := by
      dsimp only [e₂]; rw [inner_smul_right, hν0_orth_ν'0, mul_zero]
    have hu2 : inner ℝ u e₂ = 0 := by
      dsimp only [e₂]; rw [inner_smul_right, hu_orth_ν'0, mul_zero]
    exact mem_orth_two_eq_smul_unit hν0_norm he₂_norm hu_norm h12 hu_orth_ν0 hu2 hw1 hw2
  have hρ_0 : ρ 0 = 0 := by simp [ρ]
  have hX_slice_deriv : ∀ s : ℝ, |s| < r₀ →
      HasDerivAt (fun r : ℝ => X (r • basisVec2 0)) (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) s := by
    intro s hs
    have hzQ : s • basisVec2 0 ∈ Q := by simpa using hmem_Q s 0 hs (by simpa using hr₀_pos)
    have hl : HasDerivAt (fun r : ℝ => r • basisVec2 0) (basisVec2 0) s := by
      have h := (hasDerivAt_id s).smul_const (basisVec2 0); rwa [one_smul] at h
    exact ((hX_c2 _ hzQ.1 hzQ.2).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hl
  have hρ_deriv : ∀ s : ℝ, |s| < r₀ →
      HasDerivAt ρ (inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) u) s := by
    intro s hs
    simpa [ρ] using ((hX_slice_deriv s hs).sub_const (X 0)).inner ℝ (hasDerivAt_const s u)
  have hρ_deriv_ne : ∀ s : ℝ, |s| < r₀ → deriv ρ s ≠ 0 := by
    intro s hs h0
    have h1 : inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) u = 0 := by
      rw [← (hρ_deriv s hs).deriv]; exact h0
    have h2 := hd0X_par_u s hs
    rw [h1, zero_smul] at h2
    have hzQ : s • basisVec2 0 ∈ Q := by simpa using hmem_Q s 0 hs (by simpa using hr₀_pos)
    exact hd0X_ne _ hzQ.1 hzQ.2 h2
  have hρ_deriv_0_pos : 0 < deriv ρ 0 := by
    rw [(hρ_deriv 0 (by simpa using hr₀_pos)).deriv]
    rw [show (0 : ℝ) • basisVec2 0 = 0 from zero_smul ℝ (basisVec2 0)]
    dsimp only [u]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖fderiv ℝ X 0 (basisVec2 0)‖ := norm_pos_iff.mpr (hd0X_ne 0 h0_Q.1 h0_Q.2)
    have : ‖fderiv ℝ X 0 (basisVec2 0)‖⁻¹ * ‖fderiv ℝ X 0 (basisVec2 0)‖ ^ 2 =
        ‖fderiv ℝ X 0 (basisVec2 0)‖ := by field_simp [hpos.ne']
    linarith
  have hρ_deriv_cont : ContinuousOn (deriv ρ) (Set.Ioo (-r₀) r₀) := by
    have h1 : ContinuousOn (fun s : ℝ => inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) u)
        (Set.Ioo (-r₀) r₀) := by
      intro s hs
      have hzQ : s • basisVec2 0 ∈ Q := by
        simpa using hmem_Q s 0 (abs_lt.mpr hs) (by simpa using hr₀_pos)
      have hfd_c : ContinuousAt (fderiv ℝ X) (s • basisVec2 0) :=
        (hX_c2 _ hzQ.1 hzQ.2).continuousAt_fderiv (by simp)
      have hline_c : ContinuousAt (fun r : ℝ => r • basisVec2 0) s :=
        continuousAt_id.smul continuousAt_const
      have hcomp : ContinuousAt (fun r : ℝ => fderiv ℝ X (r • basisVec2 0) (basisVec2 0)) s :=
        (ContinuousAt.comp (g := fderiv ℝ X) (f := fun r : ℝ => r • basisVec2 0) hfd_c hline_c).clm_apply
          continuousAt_const
      exact (hcomp.inner continuousAt_const).continuousWithinAt
    refine h1.congr fun s hs => ?_
    exact (hρ_deriv s (abs_lt.mpr hs)).deriv
  have hρ_deriv_pos : ∀ s ∈ Set.Ioo (-r₀) r₀, 0 < deriv ρ s := by
    intro s hs
    by_contra hle
    push Not at hle
    have hlt : deriv ρ s < 0 := lt_of_le_of_ne hle (hρ_deriv_ne s (abs_lt.mpr hs))
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := by constructor <;> linarith
    have hzero_mem : (0 : ℝ) ∈ deriv ρ '' Set.Ioo (-r₀) r₀ := by
      have hconn : IsPreconnected (deriv ρ '' Set.Ioo (-r₀) r₀) :=
        isPreconnected_Ioo.image (deriv ρ) hρ_deriv_cont
      exact hconn.Icc_subset ⟨s, hs, rfl⟩ ⟨0, h0_mem, rfl⟩ ⟨hlt.le, hρ_deriv_0_pos.le⟩
    rcases hzero_mem with ⟨s', hs', h0⟩
    exact hρ_deriv_ne s' (abs_lt.mpr hs') h0
  have hX_line : ∀ s : ℝ, |s| < r₀ → X (s • basisVec2 0) = X 0 + ρ s • u := by
    intro s hs
    let D : ℝ → E3 := fun r => X (r • basisVec2 0) - (X 0 + ρ r • u)
    have hD_deriv : ∀ r ∈ Set.Ioo (-r₀) r₀, HasDerivAt D 0 r := by
      intro r hr
      have hr' : |r| < r₀ := abs_lt.mpr hr
      have h1 := hX_slice_deriv r hr'
      have h2 := ((hρ_deriv r hr').smul_const u).const_add (X 0)
      have h3 := h1.sub h2
      have hzero : fderiv ℝ X (r • basisVec2 0) (basisVec2 0) -
          inner ℝ (fderiv ℝ X (r • basisVec2 0) (basisVec2 0)) u • u = 0 := by
        rw [← hd0X_par_u r hr', sub_self]
      rwa [hzero] at h3
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hD_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hD_deriv r hr).deriv)
      (abs_lt.mp hs) (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀)
    have hD0 : D 0 = 0 := by simp [D, hρ_0]
    rw [hD0] at hconst
    exact sub_eq_zero.mp hconst
  have hν'_c1_0 : ContDiffAt ℝ 1 (deriv ν) 0 :=
    ((hν_c2 0 (by simpa using hr₀_pos)).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hd0X_t_deriv : ∀ s : ℝ, |s| < r₀ →
      inner ℝ (fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 0) (basisVec2 1)) (deriv ν 0) +
      inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) (deriv (deriv ν) 0) = 0 := by
    intro s hs
    have hzQ : s • basisVec2 0 ∈ Q := by simpa using hmem_Q s 0 hs (by simpa using hr₀_pos)
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ X (s • basisVec2 0 + t • basisVec2 1) (basisVec2 0))
        (fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 1) (basisVec2 0)) 0 :=
      fderiv_apply_deriv_eq_snd (hX_c2 _ hzQ.1 hzQ.2) (basisVec2 1) (basisVec2 0)
    have h2 : HasDerivAt (deriv ν) (deriv (deriv ν) 0) 0 :=
      (hν'_c1_0.differentiableAt (by simp)).hasDerivAt
    have hprod := h1.inner ℝ h2
    have hev : (fun t : ℝ => inner ℝ (fderiv ℝ X (s • basisVec2 0 + t • basisVec2 1) (basisVec2 0)) (deriv ν t)) =ᶠ[𝓝 (0 : ℝ)]
        (fun _ => (0 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀)] with t ht
      have hztQ : s • basisVec2 0 + t • basisVec2 1 ∈ Q := hmem_Q s t hs (abs_lt.mpr ht)
      have hc1 : (s • basisVec2 0 + t • basisVec2 1) 1 = t := by simp [basisVec2]
      have h0 := hd0X_orth_ν' _ hztQ
      rwa [hc1] at h0
    have hzero := (hprod.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    have hsymm : fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 1) (basisVec2 0) =
        fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 0) (basisVec2 1) :=
      (hX_c2 _ hzQ.1 hzQ.2).isSymmSndFDerivAt (by simp) (basisVec2 1) (basisVec2 0)
    have hadd0 : s • basisVec2 0 + (0 : ℝ) • basisVec2 1 = s • basisVec2 0 := by
      rw [zero_smul, add_zero]
    rw [hadd0, hsymm] at hzero
    linarith
  have hlin_all : ∀ s : ℝ, |s| < r₀ →
      inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 1)) (deriv ν 0) =
        inner ℝ (fderiv ℝ X 0 (basisVec2 1)) (deriv ν 0) - ρ s * inner ℝ u (deriv (deriv ν) 0) := by
    let ψ : ℝ → ℝ := fun s =>
      inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 1)) (deriv ν 0) +
        inner ℝ (X (s • basisVec2 0)) (deriv (deriv ν) 0)
    have hψ_deriv : ∀ s ∈ Set.Ioo (-r₀) r₀, HasDerivAt ψ 0 s := by
      intro s hs
      have hs' : |s| < r₀ := abs_lt.mpr hs
      have hzQ : s • basisVec2 0 ∈ Q := by simpa using hmem_Q s 0 hs' (by simpa using hr₀_pos)
      have h1 : HasDerivAt (fun r : ℝ => fderiv ℝ X (r • basisVec2 0) (basisVec2 1))
          (fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 0) (basisVec2 1)) s := by
        have hγ : HasDerivAt (fun r : ℝ => r • basisVec2 0) (basisVec2 0) s := by
          have h := (hasDerivAt_id s).smul_const (basisVec2 0)
          rwa [one_smul] at h
        have hfd_diff : DifferentiableAt ℝ (fderiv ℝ X) (s • basisVec2 0) :=
          ((hX_c2 _ hzQ.1 hzQ.2).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hcomp : HasDerivAt (fun r : ℝ => fderiv ℝ X (r • basisVec2 0))
            (fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 0)) s :=
          hfd_diff.hasFDerivAt.comp_hasDerivAt s hγ
        simpa using hcomp.clm_apply (hasDerivAt_const s (basisVec2 1))
      have h1_in : HasDerivAt (fun r : ℝ => inner ℝ (fderiv ℝ X (r • basisVec2 0) (basisVec2 1)) (deriv ν 0))
          (inner ℝ (fderiv ℝ (fderiv ℝ X) (s • basisVec2 0) (basisVec2 0) (basisVec2 1)) (deriv ν 0)) s := by
        have h := (innerSL ℝ (deriv ν 0)).hasFDerivAt.comp_hasDerivAt s h1
        simp_rw [real_inner_comm (deriv ν 0)]
        exact h
      have h2_in : HasDerivAt (fun r : ℝ => inner ℝ (X (r • basisVec2 0)) (deriv (deriv ν) 0))
          (inner ℝ (fderiv ℝ X (s • basisVec2 0) (basisVec2 0)) (deriv (deriv ν) 0)) s := by
        have h := (innerSL ℝ (deriv (deriv ν) 0)).hasFDerivAt.comp_hasDerivAt s (hX_slice_deriv s hs')
        simp_rw [real_inner_comm (deriv (deriv ν) 0)]
        exact h
      have hsum := h1_in.add h2_in
      rw [hd0X_t_deriv s hs'] at hsum
      exact hsum
    intro s hs
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hψ_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hψ_deriv r hr).deriv)
      (abs_lt.mp hs) (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀)
    have hdiff_X : X (s • basisVec2 0) - X 0 = ρ s • u := by
      rw [hX_line s hs, add_sub_cancel_left]
    have hsub : inner ℝ (X (s • basisVec2 0)) (deriv (deriv ν) 0) -
        inner ℝ (X 0) (deriv (deriv ν) 0) = ρ s * inner ℝ u (deriv (deriv ν) 0) := by
      rw [← inner_sub_left, hdiff_X, inner_smul_left]; simp
    dsimp only [ψ] at hconst
    rw [show (0 : ℝ) • basisVec2 0 = 0 from zero_smul ℝ (basisVec2 0)] at hconst
    linarith
  refine ⟨u, ρ, hu_norm, hu_orth_ν0, hρ_0, hρ_deriv, hρ_deriv_pos, ?_, hX_line, hlin_all⟩
  intro s hs
  rw [hd0X_par_u s hs, (hρ_deriv s hs).deriv]

private lemma local_ruling_of_mem_U1
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hB_c2 : IsC2Endom B)
    (hB_sa : IsSelfAdjointEndom B)
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F_B)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (hdet0 : ∀ p : S2, F_B p ∈ interior (closedConvexHull ℝ (Set.range F_B)) →
      (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0)
    {L : ℝ} (hL_nn : 0 ≤ L)
    (hL_bound : ∀ (p : S2) (v : TangentSpace (𝓡 2) p) (w : E3),
      w = mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p v → ‖w‖ ≤ L * ‖v‖)
    {p₀ : S2}
    (hp₀_int : F_B p₀ ∈ interior (closedConvexHull ℝ (Set.range F_B)))
    (hp₀_tr : trB B p₀ ≠ 0) :
    ∃ (V : Set S2) (u : E3) (δ α : ℝ) (γ : ℝ → S2),
      IsOpen V ∧ p₀ ∈ V ∧ ‖u‖ = 1 ∧ inner ℝ u (N_B p₀) = 0 ∧ 0 < δ ∧
      γ 0 = p₀ ∧
      (∀ r ∈ Set.Ioo (-δ) δ, F_B (γ r) ∈ interior (closedConvexHull ℝ (Set.range F_B)) ∧
        trB B (γ r) ≠ 0) ∧
      (∀ r ∈ Set.Ioo (-δ) δ, F_B (γ r) = F_B p₀ + r • u) ∧
      (∀ r ∈ Set.Ioo (-δ) δ, N_B (γ r) = N_B p₀) ∧
      (∀ r ∈ Set.Ioo (-δ) δ, (trB B (γ r))⁻¹ = (trB B p₀)⁻¹ + α * r) ∧
      (∀ r₁ ∈ Set.Ioo (-δ) δ, ∀ r₂ ∈ Set.Ioo (-δ) δ, dist (γ r₁) (γ r₂) ≤ L * |r₁ - r₂|) ∧
      (∀ q ∈ V, N_B q = N_B p₀ → ∃ r ∈ Set.Ioo (-δ) δ, q = γ r) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hF_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 F_B := hF_c3.of_le (by norm_num)
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  have hcoe_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  let K_B : Set E3 := closedConvexHull ℝ (Set.range F_B)
  let U₁ : Set S2 := F_B ⁻¹' interior K_B ∩ {q : S2 | trB B q ≠ 0}
  let e := extChartAt (𝓡 2) p₀
  let y₀ : E2 := e p₀
  have hp₀_src : p₀ ∈ e.source := mem_extChartAt_source p₀
  have hsymm_y₀ : e.symm y₀ = p₀ := e.left_inv hp₀_src
  let f : E2 → E3 := F_B ∘ e.symm
  let g : E2 → E3 := N_B ∘ e.symm
  obtain ⟨r₀, hΨ, a, hr₀_pos, hsymm_0, hchart⟩ :=
    local_flat_chart_of_mem_U1 hB_c2 hF_c3 hN_c2 hF_iso hWeing hp₀_int hp₀_tr
  have hq0 : e.symm (hΨ.symm 0) = p₀ := by rw [hsymm_0]; exact hsymm_y₀
  let Q : Set E2 := {z : E2 | |z 0| < r₀ ∧ |z 1| < r₀}
  have hQ_c2 : ∀ z ∈ Q, ContDiffAt ℝ 2 hΨ.symm z := fun z hz => (hchart z hz.1 hz.2).1
  have hQ_tgt : ∀ z ∈ Q, z ∈ hΨ.target := fun z hz => (hchart z hz.1 hz.2).2.1
  have hQ_etgt : ∀ z ∈ Q, hΨ.symm z ∈ e.target := fun z hz => (hchart z hz.1 hz.2).2.2.1
  have hQ_U1 : ∀ z ∈ Q, e.symm (hΨ.symm z) ∈ U₁ := fun z hz =>
    ⟨(hchart z hz.1 hz.2).2.2.2.1, (hchart z hz.1 hz.2).2.2.2.2.1⟩
  have hQ_dΨ0_ne : ∀ z ∈ Q, fderiv ℝ hΨ.symm z (basisVec2 0) ≠ 0 :=
    fun z hz => (hchart z hz.1 hz.2).2.2.2.2.2.2
  have h0_Q : (0 : E2) ∈ Q := by simp [Q, hr₀_pos]
  let X : E2 → E3 := fun z => F_B (e.symm (hΨ.symm z))
  let n : E2 → E3 := fun z => N_B (e.symm (hΨ.symm z))
  have hX_c2 : ∀ z ∈ Q, ContDiffAt ℝ 2 X z := fun z hz =>
    (contDiffAt_comp_extChartAt_symm_E3 hF_c2 p₀ (hQ_etgt z hz)).comp z (hQ_c2 z hz)
  have hn_c2 : ∀ z ∈ Q, ContDiffAt ℝ 2 n z := fun z hz =>
    (contDiffAt_comp_extChartAt_symm_E3 hN_c2 p₀ (hQ_etgt z hz)).comp z (hQ_c2 z hz)
  let tangVec (z : E2) (v : E2) : TangentSpace (𝓡 2) (e.symm (hΨ.symm z)) :=
    mfderiv (𝓡 2) (𝓡 2) e.symm (hΨ.symm z) (fderiv ℝ hΨ.symm z v)
  have hfderiv_X : ∀ z ∈ Q, ∀ v : E2,
      fderiv ℝ X z v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B (e.symm (hΨ.symm z)) (tangVec z v) := by
    intro z hz v
    have h1 : DifferentiableAt ℝ f (hΨ.symm z) :=
      (contDiffAt_comp_extChartAt_symm_E3 hF_c1 p₀ (hQ_etgt z hz)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ hΨ.symm z := (hQ_c2 z hz).differentiableAt (by simp)
    have hc : fderiv ℝ X z = (fderiv ℝ f (hΨ.symm z)).comp (fderiv ℝ hΨ.symm z) :=
      fderiv_comp z h1 h2
    rw [hc, ContinuousLinearMap.comp_apply]
    exact fderiv_comp_extChartAt_symm_E3 hF_c1 p₀ (hQ_etgt z hz) (fderiv ℝ hΨ.symm z v)
  have hfderiv_n : ∀ z ∈ Q, ∀ v : E2,
      fderiv ℝ n z v = mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B (e.symm (hΨ.symm z)) (tangVec z v) := by
    intro z hz v
    have h1 : DifferentiableAt ℝ g (hΨ.symm z) :=
      (contDiffAt_comp_extChartAt_symm_E3 hN_c1 p₀ (hQ_etgt z hz)).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ hΨ.symm z := (hQ_c2 z hz).differentiableAt (by simp)
    have hc : fderiv ℝ n z = (fderiv ℝ g (hΨ.symm z)).comp (fderiv ℝ hΨ.symm z) :=
      fderiv_comp z h1 h2
    rw [hc, ContinuousLinearMap.comp_apply]
    exact fderiv_comp_extChartAt_symm_E3 hN_c1 p₀ (hQ_etgt z hz) (fderiv ℝ hΨ.symm z v)
  -- Step 3: Show <n z, a> = <N_B p₀, a> + z 1 on Q, hence ∂₀ n = 0 and n(s e₀ + t e₁) = ν t
  have hn_dot_a : ∀ z ∈ Q, inner ℝ (n z) a = inner ℝ (N_B p₀) a + z 1 :=
    fun z hz => (hchart z hz.1 hz.2).2.2.2.2.2.1
  have hQ_open : IsOpen Q :=
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const)
  have hdn_dot_a : ∀ z ∈ Q, ∀ v : E2, inner ℝ (fderiv ℝ n z v) a = v 1 := by
    intro z hz v
    have hdiff : HasFDerivAt (fun w : E2 => inner ℝ a (n w))
        ((innerSL ℝ a).comp (fderiv ℝ n z)) z :=
      (innerSL ℝ a).hasFDerivAt.comp z ((hn_c2 z hz).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasFDerivAt (fun w : E2 => inner ℝ (N_B p₀) a + w 1)
        (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ) z := by
      have h1 := (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).hasFDerivAt (x := z)
      exact h1.const_add (inner ℝ (N_B p₀) a)
    have heq_ev : (fun w : E2 => inner ℝ a (n w)) =ᶠ[𝓝 z]
        (fun w : E2 => inner ℝ (N_B p₀) a + w 1) := by
      filter_upwards [hQ_open.mem_nhds hz] with w hw
      rw [real_inner_comm]; exact hn_dot_a w hw
    have hsame := (hdiff.congr_of_eventuallyEq heq_ev.symm).unique hlin
    have hv := congr_arg (fun T => T v) hsame
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.proj_apply] at hv
    rwa [real_inner_comm] at hv
  have hd1n_ne : ∀ z ∈ Q, fderiv ℝ n z (basisVec2 1) ≠ 0 := by
    intro z hz h0
    have h1 := hdn_dot_a z hz (basisVec2 1)
    rw [h0, inner_zero_left] at h1
    simp [basisVec2] at h1
  have hd0n_eq_zero : ∀ z ∈ Q, fderiv ℝ n z (basisVec2 0) = 0 := by
    intro z hz
    have hq_int : F_B (e.symm (hΨ.symm z)) ∈ interior K_B := (hQ_U1 z hz).1
    have hdetz : (endomInChart B (e.symm (hΨ.symm z))
        (extChartAt (𝓡 2) (e.symm (hΨ.symm z)) (e.symm (hΨ.symm z)))).det = 0 :=
      hdet0 _ hq_int
    obtain ⟨c, hc⟩ := dN_rank_le_one_of_det_zero hWeing (e.symm (hΨ.symm z)) hdetz
      (tangVec z (basisVec2 0)) (tangVec z (basisVec2 1))
      (fderiv ℝ n z (basisVec2 0)) (fderiv ℝ n z (basisVec2 1))
      (hfderiv_n z hz (basisVec2 0)) (hfderiv_n z hz (basisVec2 1)) (hd1n_ne z hz)
    have h0 : inner ℝ (fderiv ℝ n z (basisVec2 0)) a = 0 := by
      rw [hdn_dot_a z hz (basisVec2 0)]; simp [basisVec2]
    have h1 : inner ℝ (fderiv ℝ n z (basisVec2 1)) a = 1 := by
      rw [hdn_dot_a z hz (basisVec2 1)]; simp [basisVec2]
    rw [hc, inner_smul_left, h1, mul_one] at h0
    simp only [conj_trivial] at h0
    rw [hc, h0, zero_smul]
  -- Define ν(t) = n(t • e₁) and prove n(s e₀ + t e₁) = ν t
  let ν : ℝ → E3 := fun t => n (t • basisVec2 1)
  have hmem_Q : ∀ s t : ℝ, |s| < r₀ → |t| < r₀ → s • basisVec2 0 + t • basisVec2 1 ∈ Q := by
    intro s t hs ht
    refine ⟨?_, ?_⟩ <;> simp [basisVec2, hs, ht]
  have hn_indep_s : ∀ s t : ℝ, |s| < r₀ → |t| < r₀ →
      n (s • basisVec2 0 + t • basisVec2 1) = ν t := by
    intro s t hs ht
    let ψ : ℝ → E3 := fun r => n (r • basisVec2 0 + t • basisVec2 1)
    have hψ_deriv : ∀ r ∈ Set.Ioo (-r₀) r₀, HasDerivAt ψ 0 r := by
      intro r hr
      have hr' : |r| < r₀ := abs_lt.mpr hr
      have hzQ : r • basisVec2 0 + t • basisVec2 1 ∈ Q := hmem_Q r t hr' ht
      have hline : HasDerivAt (fun x : ℝ => x • basisVec2 0 + t • basisVec2 1) (basisVec2 0) r := by
        have h := ((hasDerivAt_id r).smul_const (basisVec2 0)).add_const (t • basisVec2 1)
        rwa [one_smul] at h
      have hcomp := ((hn_c2 _ hzQ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r hline
      rwa [hd0n_eq_zero _ hzQ] at hcomp
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun r hr => (hψ_deriv r hr).differentiableAt.differentiableWithinAt)
      (fun r hr => (hψ_deriv r hr).deriv)
      (abs_lt.mp hs) (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀)
    simpa [ψ, ν] using hconst
  have hν_c2 : ∀ t : ℝ, |t| < r₀ → ContDiffAt ℝ 2 ν t := by
    intro t ht
    have hzQ : t • basisVec2 1 ∈ Q := by
      simpa using hmem_Q 0 t (by simpa using hr₀_pos) ht
    have hline : ContDiffAt ℝ 2 (fun x : ℝ => x • basisVec2 1) t :=
      contDiffAt_id.smul contDiffAt_const
    change ContDiffAt ℝ 2 (n ∘ fun x : ℝ => x • basisVec2 1) t
    exact (hn_c2 _ hzQ).comp t hline
  have hν_deriv_eq : ∀ z ∈ Q, deriv ν (z 1) = fderiv ℝ n z (basisVec2 1) := by
    intro z hz
    have h1 : HasDerivAt (fun t : ℝ => z + (t - z 1) • basisVec2 1) (basisVec2 1) (z 1) := by
      have h := (((hasDerivAt_id (z 1)).sub_const (z 1)).smul_const (basisVec2 1)).const_add z
      rwa [one_smul] at h
    have h2 : HasDerivAt (fun t : ℝ => n (z + (t - z 1) • basisVec2 1))
        (fderiv ℝ n z (basisVec2 1)) (z 1) := by
      have hfd : HasFDerivAt n (fderiv ℝ n z) (z + (z 1 - z 1) • basisVec2 1) := by
        simpa using ((hn_c2 z hz).differentiableAt (by simp)).hasFDerivAt
      exact hfd.comp_hasDerivAt (z 1) h1
    have hev : (fun t : ℝ => n (z + (t - z 1) • basisVec2 1)) =ᶠ[𝓝 (z 1)] ν := by
      have hI : Set.Ioo (-r₀) r₀ ∈ 𝓝 (z 1) := isOpen_Ioo.mem_nhds (abs_lt.mp hz.2)
      filter_upwards [hI] with t ht
      have hzeq : z + (t - z 1) • basisVec2 1 = z 0 • basisVec2 0 + t • basisVec2 1 := by
        ext i; fin_cases i <;> simp [basisVec2]
      rw [hzeq]
      exact hn_indep_s (z 0) t hz.1 (abs_lt.mpr ht)
    exact (h2.congr_of_eventuallyEq hev.symm).deriv
  -- Step 4-6: Apply pure-Euclidean developable slice lemma to (X, ν)
  have hX_orth_ν : ∀ z : E2, |z 0| < r₀ → |z 1| < r₀ → ∀ v : E2,
      inner ℝ (fderiv ℝ X z v) (ν (z 1)) = 0 := by
    intro z hz0 hz1 v
    have hzQ : z ∈ Q := ⟨hz0, hz1⟩
    have hzeq : z = z 0 • basisVec2 0 + z 1 • basisVec2 1 := by
      ext i; fin_cases i <;> simp [basisVec2]
    have hnz : n z = ν (z 1) := by
      conv_lhs => rw [hzeq]
      exact hn_indep_s (z 0) (z 1) hz0 hz1
    let zF : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B (e.symm (hΨ.symm z)) (tangVec z v)
    rw [← hnz, hfderiv_X z hzQ v]
    change inner ℝ zF (n z) = 0
    rw [real_inner_comm]
    exact (hN_unit (e.symm (hΨ.symm z))).2 (tangVec z v)
  have hν0_eq : ν 0 = N_B p₀ := by dsimp only [ν, n]; rw [zero_smul, hq0]
  have hν0_norm : ‖ν 0‖ = 1 := by rw [hν0_eq]; exact (hN_unit p₀).1
  have hν'0_ne : deriv ν 0 ≠ 0 := by
    have h1 := hν_deriv_eq 0 h0_Q
    simp only [PiLp.zero_apply] at h1
    rw [h1]
    exact hd1n_ne 0 h0_Q
  have hν0_orth_ν'0 : inner ℝ (ν 0) (deriv ν 0) = 0 := by
    have hd : HasDerivAt (fun t : ℝ => inner ℝ (ν t) (ν t)) (2 * inner ℝ (ν 0) (deriv ν 0)) 0 := by
      have h := ((hν_c2 0 (by simpa using hr₀_pos)).differentiableAt (by simp)).hasDerivAt
      have h2 := h.inner ℝ h
      rw [real_inner_comm (ν 0) (deriv ν 0), ← two_mul] at h2
      exact h2
    have hev : (fun t : ℝ => inner ℝ (ν t) (ν t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (1 : ℝ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (by constructor <;> linarith : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀)] with t ht
      rw [real_inner_self_eq_norm_sq]
      have h1 : ‖ν t‖ = 1 := (hN_unit (e.symm (hΨ.symm (t • basisVec2 1)))).1
      rw [h1]; norm_num
    have h0 := (hd.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    linarith
  have hd0X_ne : ∀ z : E2, |z 0| < r₀ → |z 1| < r₀ → fderiv ℝ X z (basisVec2 0) ≠ 0 := by
    intro z hz0 hz1 h0
    have hzQ : z ∈ Q := ⟨hz0, hz1⟩
    rw [hfderiv_X z hzQ (basisVec2 0)] at h0
    have htv0 : tangVec z (basisVec2 0) = 0 := by
      let z₀ : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B (e.symm (hΨ.symm z)) (tangVec z (basisVec2 0))
      have hz₀ : z₀ = 0 := h0
      have h1 : inner ℝ z₀ z₀ = inner ℝ (tangVec z (basisVec2 0)) (tangVec z (basisVec2 0)) :=
        hF_iso _ _ _
      rw [hz₀, inner_zero_left] at h1
      exact inner_self_eq_zero.mp h1.symm
    have hcomp1 := mfderiv_extChartAt_comp_symm p₀ (hQ_etgt z hzQ)
    have hfd_symm0 : fderiv ℝ hΨ.symm z (basisVec2 0) = 0 := by
      have h1 : (mfderiv (𝓡 2) (𝓡 2) e (e.symm (hΨ.symm z))) (tangVec z (basisVec2 0)) =
          fderiv ℝ hΨ.symm z (basisVec2 0) :=
        congr_arg (fun T => T (fderiv ℝ hΨ.symm z (basisVec2 0))) hcomp1
      rw [htv0, map_zero] at h1
      exact h1.symm
    exact hQ_dΨ0_ne z hzQ hfd_symm0
  obtain ⟨u, ρ, hu_norm, hu_orth_ν0, hρ_0, hρ_deriv, hρ_deriv_pos, hd0X_par_u, hX_line_0, hlin_all⟩ :=
    developable_slice_line_and_linear_deriv hr₀_pos (fun z hz0 hz1 => hX_c2 z ⟨hz0, hz1⟩)
      hν_c2 hX_orth_ν hν0_norm hν'0_ne hν0_orth_ν'0 hd0X_ne
  have hX0 : X 0 = F_B p₀ := by dsimp only [X]; rw [hq0]
  have hX_line : ∀ s : ℝ, |s| < r₀ → X (s • basisVec2 0) = F_B p₀ + ρ s • u := fun s hs => by
    rw [← hX0]; exact hX_line_0 s hs
  let α : ℝ := -(inner ℝ u (deriv (deriv ν) 0)) / ‖deriv ν 0‖ ^ 2
  have hinv_tr_slice : ∀ s : ℝ, |s| < r₀ →
      (trB B (e.symm (hΨ.symm (s • basisVec2 0))))⁻¹ = (trB B p₀)⁻¹ + α * ρ s := by
    intro s hs
    have htr_eq_at : ∀ r : ℝ, |r| < r₀ →
        (trB B (e.symm (hΨ.symm (r • basisVec2 0))))⁻¹ =
          inner ℝ (fderiv ℝ X (r • basisVec2 0) (basisVec2 1)) (deriv ν 0) / ‖deriv ν 0‖ ^ 2 := by
      intro r hr
      have hzQ : r • basisVec2 0 ∈ Q := by simpa using hmem_Q r 0 hr (by simpa using hr₀_pos)
      have hdetr : (endomInChart B (e.symm (hΨ.symm (r • basisVec2 0)))
          (extChartAt (𝓡 2) (e.symm (hΨ.symm (r • basisVec2 0)))
            (e.symm (hΨ.symm (r • basisVec2 0))))).det = 0 :=
        hdet0 _ (hQ_U1 _ hzQ).1
      have hdN_eq : mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B (e.symm (hΨ.symm (r • basisVec2 0)))
          (tangVec (r • basisVec2 0) (basisVec2 1)) = deriv ν 0 := by
        rw [← hfderiv_n _ hzQ (basisVec2 1)]
        have h1 := hν_deriv_eq (r • basisVec2 0) hzQ
        have hc1 : (r • basisVec2 0) 1 = 0 := by simp [basisVec2]
        rw [hc1] at h1
        exact h1.symm
      exact inv_trB_eq_inner_div_norm_sq hB_sa hF_iso hWeing
        (e.symm (hΨ.symm (r • basisVec2 0))) hdetr (tangVec (r • basisVec2 0) (basisVec2 1))
        (fderiv ℝ X (r • basisVec2 0) (basisVec2 1)) (deriv ν 0)
        (hfderiv_X _ hzQ (basisVec2 1)) hdN_eq.symm hν'0_ne
    have h1 := htr_eq_at s hs
    have h0 := htr_eq_at 0 (by simpa using hr₀_pos)
    rw [show (0 : ℝ) • basisVec2 0 = 0 from zero_smul ℝ (basisVec2 0), hq0] at h0
    rw [h1, h0, hlin_all s hs]
    dsimp only [α]
    have hden : ‖deriv ν 0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hν'0_ne)
    field_simp [hden]
    ring
  -- Step 7: Lipschitz bound along the t = 0 slice: dist (q s₁) (q s₂) ≤ L * |ρ s₁ - ρ s₂|
  let q_slice : ℝ → S2 := fun s => e.symm (hΨ.symm (s • basisVec2 0))
  have hslice_lip : ∀ s₁ ∈ Set.Ioo (-r₀) r₀, ∀ s₂ ∈ Set.Ioo (-r₀) r₀,
      dist (q_slice s₁) (q_slice s₂) ≤ L * |ρ s₁ - ρ s₂| := by
    have hle_case : ∀ {a b : ℝ}, a ∈ Set.Ioo (-r₀) r₀ → b ∈ Set.Ioo (-r₀) r₀ → a ≤ b →
        ‖(q_slice b : E3) - (q_slice a : E3)‖ ≤ L * (ρ b - ρ a) := by
      intro a b ha hb hab
      let ι_curve : ℝ → E3 := fun s => (q_slice s : E3)
      have hι_deriv : ∀ s ∈ Set.Ioo (-r₀) r₀,
          HasDerivAt ι_curve ((mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (q_slice s)
            (tangVec (s • basisVec2 0) (basisVec2 0)) : E3)) s := by
        intro s hs
        have hzQ : s • basisVec2 0 ∈ Q := by
          simpa using hmem_Q s 0 (abs_lt.mpr hs) (by simpa using hr₀_pos)
        have h1 : DifferentiableAt ℝ ((Subtype.val : S2 → E3) ∘ e.symm) (hΨ.symm (s • basisVec2 0)) :=
          (contDiffAt_comp_extChartAt_symm_E3 hcoe_c1 p₀ (hQ_etgt _ hzQ)).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ hΨ.symm (s • basisVec2 0) :=
          (hQ_c2 _ hzQ).differentiableAt (by simp)
        have hl : HasDerivAt (fun r : ℝ => r • basisVec2 0) (basisVec2 0) s := by
          have h := (hasDerivAt_id s).smul_const (basisVec2 0); rwa [one_smul] at h
        have hc : HasDerivAt ι_curve
            (fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) (hΨ.symm (s • basisVec2 0))
              (fderiv ℝ hΨ.symm (s • basisVec2 0) (basisVec2 0))) s := by
          have hraw := (h1.hasFDerivAt.comp (s • basisVec2 0) h2.hasFDerivAt).comp_hasDerivAt s hl
          exact hraw
        have heval : fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) (hΨ.symm (s • basisVec2 0))
            (fderiv ℝ hΨ.symm (s • basisVec2 0) (basisVec2 0)) =
            (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (q_slice s)
              (tangVec (s • basisVec2 0) (basisVec2 0)) : E3) :=
          fderiv_comp_extChartAt_symm_E3 hcoe_c1 p₀ (hQ_etgt _ hzQ) _
        rwa [heval] at hc
      by_cases hdiff0 : (q_slice b : E3) - (q_slice a : E3) = 0
      · rw [hdiff0, norm_zero]
        have hρ_mono : MonotoneOn ρ (Set.Ioo (-r₀) r₀) :=
          monotoneOn_of_deriv_nonneg (convex_Ioo (-r₀) r₀)
            (fun s hs => (hρ_deriv s (abs_lt.mpr hs)).continuousAt.continuousWithinAt)
            (fun s hs => by
              have hs' : s ∈ Set.Ioo (-r₀) r₀ := interior_subset hs
              exact (hρ_deriv s (abs_lt.mpr hs')).differentiableAt.differentiableWithinAt)
            (fun s hs => (hρ_deriv_pos s (interior_subset hs)).le)
        exact mul_nonneg hL_nn (sub_nonneg.mpr (hρ_mono ha hb hab))
      · let w : E3 := ‖(q_slice b : E3) - (q_slice a : E3)‖⁻¹ • ((q_slice b : E3) - (q_slice a : E3))
        have hw_norm : ‖w‖ = 1 := by
          dsimp only [w]; rw [norm_smul, norm_inv, norm_norm]
          exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdiff0)
        let h_fn : ℝ → ℝ := fun s => L * ρ s - inner ℝ (ι_curve s) w
        have hh_deriv : ∀ s ∈ Set.Ioo (-r₀) r₀,
            HasDerivAt h_fn
              (L * deriv ρ s -
                inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (q_slice s)
                  (tangVec (s • basisVec2 0) (basisVec2 0)) : E3)) w) s := by
          intro s hs
          have h1 : HasDerivAt (fun r : ℝ => L * ρ r) (L * deriv ρ s) s := by
            have h := (hρ_deriv s (abs_lt.mpr hs)).const_mul L
            rwa [← (hρ_deriv s (abs_lt.mpr hs)).deriv] at h
          have h2 : HasDerivAt (fun r : ℝ => inner ℝ (ι_curve r) w)
              (inner ℝ ((mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (q_slice s)
                (tangVec (s • basisVec2 0) (basisVec2 0)) : E3)) w) s := by
            have h := (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s (hι_deriv s hs)
            let vι0 : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (q_slice s)
              (tangVec (s • basisVec2 0) (basisVec2 0))
            change HasDerivAt (fun r : ℝ => inner ℝ (ι_curve r) w) (inner ℝ vι0 w) s
            simp_rw [real_inner_comm w]
            exact h
          exact h1.sub h2
        have hh_mono : MonotoneOn h_fn (Set.Ioo (-r₀) r₀) := by
          refine monotoneOn_of_deriv_nonneg (convex_Ioo (-r₀) r₀)
            (fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            (fun s hs => ?_)
          have hs' := interior_subset hs
          rw [(hh_deriv s hs').deriv]
          have hzQ : s • basisVec2 0 ∈ Q := by
            simpa using hmem_Q s 0 (abs_lt.mpr hs') (by simpa using hr₀_pos)
          have hnorm_tv : ‖tangVec (s • basisVec2 0) (basisVec2 0)‖ = deriv ρ s := by
            let vF : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B (q_slice s)
              (tangVec (s • basisVec2 0) (basisVec2 0))
            have h1 : ‖vF‖ = ‖tangVec (s • basisVec2 0) (basisVec2 0)‖ := by
              have hsq : ‖vF‖ ^ 2 = ‖tangVec (s • basisVec2 0) (basisVec2 0)‖ ^ 2 := by
                rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
                exact hF_iso _ _ _
              nlinarith [norm_nonneg (tangVec (s • basisVec2 0) (basisVec2 0)), norm_nonneg vF]
            have hvF_eq : vF = deriv ρ s • u := by
              dsimp only [vF, q_slice]
              rw [← hfderiv_X _ hzQ (basisVec2 0), hd0X_par_u s (abs_lt.mpr hs')]
            rw [← h1, hvF_eq, norm_smul, hu_norm, mul_one,
              Real.norm_of_nonneg (hρ_deriv_pos s hs').le]
          let vι : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (q_slice s)
            (tangVec (s • basisVec2 0) (basisVec2 0))
          have hcs : inner ℝ vι w ≤ ‖vι‖ := by
            calc inner ℝ vι w ≤ ‖vι‖ * ‖w‖ := real_inner_le_norm vι w
              _ = ‖vι‖ := by rw [hw_norm, mul_one]
          have hlb : ‖vι‖ ≤ L * ‖tangVec (s • basisVec2 0) (basisVec2 0)‖ :=
            hL_bound (q_slice s) (tangVec (s • basisVec2 0) (basisVec2 0)) vι rfl
          rw [hnorm_tv] at hlb
          change 0 ≤ L * deriv ρ s - inner ℝ vι w
          linarith
        have hle := hh_mono ha hb hab
        dsimp only [h_fn, ι_curve] at hle
        have hdot : inner ℝ ((q_slice b : E3) - (q_slice a : E3)) w =
            ‖(q_slice b : E3) - (q_slice a : E3)‖ := by
          dsimp only [w]
          rw [inner_smul_right, real_inner_self_eq_norm_sq]
          have hpos : 0 < ‖(q_slice b : E3) - (q_slice a : E3)‖ := norm_pos_iff.mpr hdiff0
          field_simp [hpos.ne']
        rw [← hdot, inner_sub_left]
        linarith
    intro s₁ hs₁ s₂ hs₂
    rcases le_total s₁ s₂ with h12 | h21
    · have h := hle_case hs₁ hs₂ h12
      have hdist : dist (q_slice s₁) (q_slice s₂) = ‖(q_slice s₂ : E3) - (q_slice s₁ : E3)‖ := by
        rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]
      rw [hdist]
      calc ‖(q_slice s₂ : E3) - (q_slice s₁ : E3)‖ ≤ L * (ρ s₂ - ρ s₁) := h
        _ ≤ L * |ρ s₁ - ρ s₂| := by
          refine mul_le_mul_of_nonneg_left ?_ hL_nn
          rw [abs_sub_comm]; exact le_abs_self _
    · have h := hle_case hs₂ hs₁ h21
      have hdist : dist (q_slice s₁) (q_slice s₂) = ‖(q_slice s₁ : E3) - (q_slice s₂ : E3)‖ := by
        rw [Subtype.dist_eq, dist_eq_norm]
      rw [hdist]
      calc ‖(q_slice s₁ : E3) - (q_slice s₂ : E3)‖ ≤ L * (ρ s₁ - ρ s₂) := h
        _ ≤ L * |ρ s₁ - ρ s₂| := mul_le_mul_of_nonneg_left (le_abs_self _) hL_nn
  -- Step 8: Invert ρ on (-r₀/2, r₀/2) to define γ on (-δ, δ) and open V around p₀
  have hρ_strictMono : StrictMonoOn ρ (Set.Ioo (-r₀) r₀) :=
    strictMonoOn_of_deriv_pos (convex_Ioo (-r₀) r₀)
      (fun s hs => (hρ_deriv s (abs_lt.mpr hs)).continuousAt.continuousWithinAt)
      (fun s hs => hρ_deriv_pos s (interior_subset hs))
  have hρ_cont : ContinuousOn ρ (Set.Icc (-(r₀ / 2)) (r₀ / 2)) := by
    intro s hs
    have hs' : |s| < r₀ := by rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    exact (hρ_deriv s hs').continuousAt.continuousWithinAt
  have hρ_neg : ρ (-(r₀ / 2)) < 0 := by
    rw [← hρ_0]
    exact hρ_strictMono (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
  have hρ_pos : 0 < ρ (r₀ / 2) := by
    rw [← hρ_0]
    exact hρ_strictMono (by constructor <;> linarith) (by constructor <;> linarith) (by linarith)
  let δ : ℝ := min (ρ (r₀ / 2)) (-ρ (-(r₀ / 2))) / 2
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have : 0 < min (ρ (r₀ / 2)) (-ρ (-(r₀ / 2))) := lt_min hρ_pos (by linarith)
    linarith
  have hδ_lt_hi : δ < ρ (r₀ / 2) := by
    dsimp only [δ]; linarith [min_le_left (ρ (r₀ / 2)) (-ρ (-(r₀ / 2)))]
  have hδ_lt_lo : ρ (-(r₀ / 2)) < -δ := by
    dsimp only [δ]; linarith [min_le_right (ρ (r₀ / 2)) (-ρ (-(r₀ / 2)))]
  have hex_s : ∀ r ∈ Set.Ioo (-δ) δ, ∃ s ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2), ρ s = r := by
    intro r hr
    have hmem : r ∈ Set.Icc (ρ (-(r₀ / 2))) (ρ (r₀ / 2)) :=
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨s, hsIcc, hsr⟩ := intermediate_value_Icc (by linarith : -(r₀ / 2) ≤ r₀ / 2) hρ_cont hmem
    refine ⟨s, ⟨?_, ?_⟩, hsr⟩
    · by_contra hle; push Not at hle
      have hseq : s = -(r₀ / 2) := le_antisymm hle hsIcc.1
      rw [hseq] at hsr; linarith [hr.1]
    · by_contra hle; push Not at hle
      have hseq : s = r₀ / 2 := le_antisymm hsIcc.2 hle
      rw [hseq] at hsr; linarith [hr.2]
  -- Choose r₁ ∈ (0, r₀/2) such that |s| < r₁ → |ρ s| < δ
  have hρ_cont0 : ContinuousAt ρ 0 := (hρ_deriv 0 (by simpa using hr₀_pos)).continuousAt
  have hev_ρ : ∀ᶠ s in 𝓝 (0 : ℝ), |ρ s| < δ := by
    have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), dist (ρ s) (ρ 0) < δ :=
      hρ_cont0.eventually (Metric.ball_mem_nhds (ρ 0) hδ_pos)
    filter_upwards [h1] with s hs
    rwa [hρ_0, Real.dist_eq, sub_zero] at hs
  obtain ⟨r₁', hr₁'_pos, hr₁'_sub⟩ := Metric.mem_nhds_iff.mp hev_ρ
  let r₁ : ℝ := min (r₀ / 2) r₁'
  have hr₁_pos : 0 < r₁ := lt_min (by linarith) hr₁'_pos
  let Q' : Set E2 := {z : E2 | |z 0| < r₁ ∧ |z 1| < r₀}
  have hQ'_open : IsOpen Q' :=
    (isOpen_lt ((EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const).inter
      (isOpen_lt ((EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous.abs) continuous_const)
  have hQ'_sub_Q : Q' ⊆ Q := fun z hz => ⟨lt_of_lt_of_le hz.1 ((min_le_left _ _).trans (by linarith only [hr₀_pos])), hz.2⟩
  let V : Set S2 := e.symm '' (hΨ.symm '' Q')
  have hV_open : IsOpen V := by
    have h1 : IsOpen (hΨ.symm '' Q') := by
      have hsub : Q' ⊆ hΨ.target := fun z hz => hQ_tgt z (hQ'_sub_Q hz)
      exact hΨ.symm.isOpen_image_of_subset_source hQ'_open hsub
    have hsub2 : hΨ.symm '' Q' ⊆ (chartAt E2 p₀).target := by
      rintro _ ⟨z, hz, rfl⟩
      simpa [e, extChartAt_target, modelWithCornersSelf_coe] using hQ_etgt z (hQ'_sub_Q hz)
    exact (chartAt E2 p₀).symm.isOpen_image_of_subset_source h1 hsub2
  have hp₀_V : p₀ ∈ V := ⟨y₀, ⟨0, ⟨by simp [hr₁_pos], by simp [hr₀_pos]⟩, hsymm_0⟩, hsymm_y₀⟩
  -- Define s_of_r and γ
  let s_of_r : ℝ → ℝ := fun r =>
    if hr : r ∈ Set.Ioo (-δ) δ then Classical.choose (hex_s r hr) else 0
  have hs_spec : ∀ r (hr : r ∈ Set.Ioo (-δ) δ),
      s_of_r r ∈ Set.Ioo (-(r₀ / 2)) (r₀ / 2) ∧ ρ (s_of_r r) = r := by
    intro r hr
    dsimp only [s_of_r]
    rw [dif_pos hr]
    exact Classical.choose_spec (hex_s r hr)
  have hs_in_r₀ : ∀ r ∈ Set.Ioo (-δ) δ, |s_of_r r| < r₀ := by
    intro r hr
    have h := (hs_spec r hr).1
    rw [abs_lt]; constructor <;> linarith only [h.1, h.2, hr₀_pos]
  have hs_0 : s_of_r 0 = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := by constructor <;> linarith only [hδ_pos]
    have hsp := hs_spec 0 h0_mem
    have h1 : s_of_r 0 ∈ Set.Ioo (-r₀) r₀ := abs_lt.mp (hs_in_r₀ 0 h0_mem)
    have h2 : (0 : ℝ) ∈ Set.Ioo (-r₀) r₀ := by constructor <;> linarith only [hr₀_pos]
    exact hρ_strictMono.injOn h1 h2 (hsp.2.trans hρ_0.symm)
  let γ : ℝ → S2 := fun r => q_slice (s_of_r r)
  refine ⟨V, u, δ, α, γ, hV_open, hp₀_V, hu_norm, ?_, hδ_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← hν0_eq]
  · dsimp only [γ, q_slice]; rw [hs_0, zero_smul, hq0]
  · intro r hr
    have hzQ : s_of_r r • basisVec2 0 ∈ Q := by
      simpa using hmem_Q (s_of_r r) 0 (hs_in_r₀ r hr) (by simpa using hr₀_pos)
    exact hQ_U1 _ hzQ
  · intro r hr
    have h1 := hX_line (s_of_r r) (hs_in_r₀ r hr)
    rw [(hs_spec r hr).2] at h1
    exact h1
  · intro r hr
    have h1 := hn_indep_s (s_of_r r) 0 (hs_in_r₀ r hr) (by simpa using hr₀_pos)
    simpa [γ, q_slice, n, hν0_eq] using h1
  · intro r hr
    have h1 := hinv_tr_slice (s_of_r r) (hs_in_r₀ r hr)
    rw [(hs_spec r hr).2] at h1
    exact h1
  · intro r₁ hr₁ r₂ hr₂
    have h1 := hslice_lip (s_of_r r₁) (abs_lt.mp (hs_in_r₀ r₁ hr₁))
      (s_of_r r₂) (abs_lt.mp (hs_in_r₀ r₂ hr₂))
    rw [(hs_spec r₁ hr₁).2, (hs_spec r₂ hr₂).2] at h1
    exact h1
  · intro q hqV hNq
    rcases hqV with ⟨y, ⟨z, hzQ', rfl⟩, rfl⟩
    have hzQ : z ∈ Q := hQ'_sub_Q hzQ'
    have hdot := hn_dot_a z hzQ
    dsimp only [n] at hdot
    rw [hNq] at hdot
    have hz1 : z 1 = 0 := by linarith
    have hz_eq : z = z 0 • basisVec2 0 := by
      ext i; fin_cases i
      · simp [basisVec2]
      · simp [basisVec2, hz1]
    have hdist0 : dist (z 0) 0 < r₁' := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_lt_of_le hzQ'.1 (min_le_right _ _)
    have hr_mem : ρ (z 0) ∈ Set.Ioo (-δ) δ := abs_lt.mp (hr₁'_sub hdist0)
    refine ⟨ρ (z 0), hr_mem, ?_⟩
    have hsp := hs_spec (ρ (z 0)) hr_mem
    have hs_eq : s_of_r (ρ (z 0)) = z 0 :=
      hρ_strictMono.injOn (abs_lt.mp (hs_in_r₀ _ hr_mem)) (abs_lt.mp hzQ.1) hsp.2
    simp only [γ, q_slice, hs_eq, ← hz_eq]

end Section4_LocalRuling

section Section5_MainProof

theorem flat_region_interior_exclusion : OMA.R_mo_283568_R1_H2_R1_H2_R1.H2 := by
  intro _ _ B F_B N_B hB hF_c3 hN_c2 hF_iso hN_unit hWeing hK_int hdet0 p_target
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  have hB_c2 : IsC2Endom B := hB.1
  have hB_sa : IsSelfAdjointEndom B := hB.2.1
  let K_B : Set E3 := closedConvexHull ℝ (Set.range F_B)
  have hFp_mem_K : ∀ p : S2, F_B p ∈ K_B := fun p =>
    subset_closedConvexHull ⟨p, rfl⟩
  have hK_closed : IsClosed K_B := isClosed_closedConvexHull
  refine ⟨subset_closure (hFp_mem_K p_target), ?_⟩
  intro hp_init
  let U : Set S2 := F_B ⁻¹' interior K_B
  have hU_open : IsOpen U := isOpen_interior.preimage hF_c1.continuous
  let U₁ : Set S2 := {p ∈ U | trB B p ≠ 0}
  by_cases hU₁_ne : U₁.Nonempty
  · -- Case 2: Some point p₀ ∈ U has trB B p₀ ≠ 0.
    rcases hU₁_ne with ⟨p₀, hp₀_int, hp₀_tr⟩
    obtain ⟨L, hL_nn, hL_bound⟩ := exists_global_lipschitz_const hF_c1 hF_iso
    obtain ⟨V₀, u₀, δ₀, α₀, γ₀, -, -, hu₀_norm, hu₀_orth, hδ₀_pos, hγ₀_0,
      hγ₀_U1, hγ₀_F, hγ₀_N, hγ₀_tr, hγ₀_lip, -⟩ :=
      local_ruling_of_mem_U1 hB_c2 hB_sa hF_c3 hN_c2 hF_iso hN_unit hWeing hdet0
        hL_nn hL_bound hp₀_int hp₀_tr
    -- Define valid ray extensions along F_B p₀ + r • u₀
    let Valid (σ : ℝ) (γ : ℝ → S2) : Prop :=
      0 ≤ σ ∧ γ 0 = p₀ ∧
      (∀ r ∈ Set.Icc 0 σ, γ r ∈ U₁) ∧
      (∀ r ∈ Set.Icc 0 σ, F_B (γ r) = F_B p₀ + r • u₀) ∧
      (∀ r ∈ Set.Icc 0 σ, N_B (γ r) = N_B p₀) ∧
      (∀ r ∈ Set.Icc 0 σ, (trB B (γ r))⁻¹ = (trB B p₀)⁻¹ + α₀ * r) ∧
      (∀ r₁ ∈ Set.Icc 0 σ, ∀ r₂ ∈ Set.Icc 0 σ, dist (γ r₁) (γ r₂) ≤ L * |r₁ - r₂|)
    -- Uniqueness of valid curves on overlapping intervals
    have huniq : ∀ {σ₁ σ₂ : ℝ} {γ₁ γ₂ : ℝ → S2},
        Valid σ₁ γ₁ → Valid σ₂ γ₂ →
        ∀ r ∈ Set.Icc 0 (min σ₁ σ₂), γ₁ r = γ₂ r := by
      intro σ₁ σ₂ γ₁ γ₂ h1 h2
      let m : ℝ := min σ₁ σ₂
      have hm_nn : 0 ≤ m := le_min h1.1 h2.1
      have hcont1 : ContinuousOn γ₁ (Set.Icc 0 m) := by
        intro r hr
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε / (L + 1), div_pos hε (by linarith), fun r' hr' hdr => ?_⟩
        have hle := h1.2.2.2.2.2.2 r' ⟨hr'.1, hr'.2.trans (min_le_left _ _)⟩
          r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
        rw [Real.dist_eq] at hdr
        have h1' : L * |r' - r| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdr.le hL_nn
        have h2' : L * (ε / (L + 1)) < ε := by
          have hpos : 0 < L + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
        linarith
      have hcont2 : ContinuousOn γ₂ (Set.Icc 0 m) := by
        intro r hr
        rw [Metric.continuousWithinAt_iff]
        intro ε hε
        refine ⟨ε / (L + 1), div_pos hε (by linarith), fun r' hr' hdr => ?_⟩
        have hle := h2.2.2.2.2.2.2 r' ⟨hr'.1, hr'.2.trans (min_le_right _ _)⟩
          r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
        rw [Real.dist_eq] at hdr
        have h1' : L * |r' - r| ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdr.le hL_nn
        have h2' : L * (ε / (L + 1)) < ε := by
          have hpos : 0 < L + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith
        linarith
      -- Let A = {r ∈ [0, m] | γ₁ r = γ₂ r}
      let A : Set ℝ := {r ∈ Set.Icc 0 m | γ₁ r = γ₂ r}
      have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hm_nn⟩, h1.2.1.trans h2.2.1.symm⟩
      have hA_closed : IsClosed A := by
        have hcomp : IsClosed {r : ℝ | r ∈ Set.Icc 0 m ∧ γ₁ r = γ₂ r} := by
          have h1c : ContinuousOn (fun r => (γ₁ r, γ₂ r)) (Set.Icc 0 m) := hcont1.prodMk hcont2
          have hdiag : IsClosed {x : S2 × S2 | x.1 = x.2} := isClosed_diagonal
          exact h1c.preimage_isClosed_of_isClosed isClosed_Icc hdiag
        exact hcomp
      -- Local agreement around any r ∈ A using local_ruling_of_mem_U1
      have hA_open_in : ∀ r ∈ A, ∃ η > 0, ∀ r' ∈ Set.Icc 0 m, |r' - r| < η → r' ∈ A := by
        intro r ⟨hrI, hr_eq⟩
        have hrU1 : γ₁ r ∈ U₁ := h1.2.2.1 r ⟨hrI.1, hrI.2.trans (min_le_left _ _)⟩
        obtain ⟨Vr, ur, δr, _, γr, hVr_open, hpr_Vr, hur_norm, -, -, -, -, hγr_F, -, -, -, hVr_fib⟩ :=
          local_ruling_of_mem_U1 hB_c2 hB_sa hF_c3 hN_c2 hF_iso hN_unit hWeing hdet0
            hL_nn hL_bound hrU1.1 hrU1.2
        have h1_ev : ∀ᶠ r' in 𝓝[Set.Icc 0 m] r, γ₁ r' ∈ Vr :=
          (hcont1 r hrI).eventually (hVr_open.mem_nhds hpr_Vr)
        have h2_ev : ∀ᶠ r' in 𝓝[Set.Icc 0 m] r, γ₂ r' ∈ Vr :=
          (hcont2 r hrI).eventually (hVr_open.mem_nhds (by rwa [← hr_eq]))
        rcases Metric.mem_nhdsWithin_iff.mp (h1_ev.and h2_ev) with ⟨η, hη_pos, hη_sub⟩
        refine ⟨η, hη_pos, fun r' hr'I hdr => ⟨hr'I, ?_⟩⟩
        have hmem : r' ∈ Metric.ball r η ∩ Set.Icc 0 m :=
          ⟨by rwa [Metric.mem_ball, Real.dist_eq], hr'I⟩
        have ⟨h1Vr, h2Vr⟩ := hη_sub hmem
        have hNr : N_B (γ₁ r) = N_B p₀ := h1.2.2.2.2.1 r ⟨hrI.1, hrI.2.trans (min_le_left _ _)⟩
        have hN1 : N_B (γ₁ r') = N_B (γ₁ r) :=
          (h1.2.2.2.2.1 r' ⟨hr'I.1, hr'I.2.trans (min_le_left _ _)⟩).trans hNr.symm
        have hN2 : N_B (γ₂ r') = N_B (γ₁ r) :=
          (h2.2.2.2.2.1 r' ⟨hr'I.1, hr'I.2.trans (min_le_right _ _)⟩).trans hNr.symm
        obtain ⟨s₁, hs₁, hq₁⟩ := hVr_fib (γ₁ r') h1Vr hN1
        obtain ⟨s₂, hs₂, hq₂⟩ := hVr_fib (γ₂ r') h2Vr hN2
        have hFeq : F_B (γ₁ r') = F_B (γ₂ r') :=
          (h1.2.2.2.1 r' ⟨hr'I.1, hr'I.2.trans (min_le_left _ _)⟩).trans
            (h2.2.2.2.1 r' ⟨hr'I.1, hr'I.2.trans (min_le_right _ _)⟩).symm
        rw [hq₁, hq₂, hγr_F s₁ hs₁, hγr_F s₂ hs₂] at hFeq
        have hsmul : (s₁ - s₂) • ur = 0 := by
          rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel hFeq)
        have hs_eq : s₁ = s₂ := sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right
          (fun h0 => by rw [h0, norm_zero] at hur_norm; norm_num at hur_norm))
        rw [hq₁, hq₂, hs_eq]
      -- Suppose γ₁ r ≠ γ₂ r; take t₀ = sInf {x ∈ [0, m] | γ₁ x ≠ γ₂ x}
      intro r hrI
      by_contra hne
      let D : Set ℝ := {x ∈ Set.Icc 0 m | γ₁ x ≠ γ₂ x}
      have hD_ne : D.Nonempty := ⟨r, hrI, hne⟩
      have hD_bdd : BddBelow D := ⟨0, fun x hx => hx.1.1⟩
      let t₀ : ℝ := sInf D
      have ht₀_I : t₀ ∈ Set.Icc 0 m :=
        ⟨le_csInf hD_ne (fun x hx => hx.1.1), (csInf_le hD_bdd ⟨hrI, hne⟩).trans hrI.2⟩
      have ht₀_A : t₀ ∈ A := by
        refine ⟨ht₀_I, ?_⟩
        by_cases ht0 : t₀ = 0
        · rw [ht0]; exact h0A.2
        · have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_I.1 (Ne.symm ht0)
          have hseq : ∀ k : ℕ, t₀ - t₀ / (k + 2 : ℝ) ∈ A := by
            intro k
            have hpos : (0 : ℝ) < k + 2 := by positivity
            have hlt_t0 : t₀ - t₀ / (k + 2 : ℝ) < t₀ := by linarith [div_pos ht₀_pos hpos]
            have hge0 : 0 ≤ t₀ - t₀ / (k + 2 : ℝ) := by
              have : t₀ / (k + 2 : ℝ) ≤ t₀ := div_le_self ht₀_pos.le (by linarith : (1 : ℝ) ≤ k + 2)
              linarith
            have hmemI : t₀ - t₀ / (k + 2 : ℝ) ∈ Set.Icc 0 m := ⟨hge0, hlt_t0.le.trans ht₀_I.2⟩
            by_contra hnotA
            have hmemD : t₀ - t₀ / (k + 2 : ℝ) ∈ D := ⟨hmemI, fun heq' => hnotA ⟨hmemI, heq'⟩⟩
            linarith [csInf_le hD_bdd hmemD]
          have htend : Tendsto (fun k : ℕ => t₀ - t₀ / (k + 2 : ℝ)) atTop (nhds t₀) := by
            have h0 : Tendsto (fun k : ℕ => t₀ / (k + 2 : ℝ)) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa using tendsto_const_nhds.sub h0
          exact (hA_closed.mem_of_tendsto htend (Eventually.of_forall hseq)).2
      obtain ⟨η, hη_pos, hη_A⟩ := hA_open_in t₀ ht₀_A
      obtain ⟨x, hxD, hxt⟩ := exists_lt_of_csInf_lt hD_ne (lt_add_of_pos_right t₀ hη_pos)
      have hle_tx : t₀ ≤ x := csInf_le hD_bdd hxD
      have hax : |x - t₀| < η := by rw [abs_of_nonneg (by linarith)]; linarith
      exact hxD.2 (hη_A x hxD.1 hax).2
    -- Define the set I of valid lengths
    let I : Set ℝ := {σ : ℝ | ∃ γ : ℝ → S2, Valid σ γ}
    have hδ_half_mem : δ₀ / 2 ∈ I := by
      refine ⟨γ₀, by linarith, hγ₀_0, ?_, ?_, ?_, ?_, ?_⟩
      · intro r hr; exact hγ₀_U1 r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · intro r hr; exact hγ₀_F r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · intro r hr; exact hγ₀_N r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · intro r hr; exact hγ₀_tr r ⟨by linarith [hr.1], by linarith [hr.2]⟩
      · intro r₁ hr₁ r₂ hr₂
        exact hγ₀_lip r₁ ⟨by linarith [hr₁.1], by linarith [hr₁.2]⟩
          r₂ ⟨by linarith [hr₂.1], by linarith [hr₂.2]⟩
    have hI_ne : I.Nonempty := ⟨δ₀ / 2, hδ_half_mem⟩
    have hI_bdd : BddAbove I := by
      have hK_comp : IsCompact K_B := isCompact_closedConvexHull_range hF_c1.continuous
      obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (F_B p₀)
      refine ⟨R, ?_⟩
      rintro σ ⟨γ, hValid⟩
      have hmem : F_B (γ σ) ∈ Metric.closedBall (F_B p₀) R := hR (hFp_mem_K (γ σ))
      rw [hValid.2.2.2.1 σ ⟨hValid.1, le_rfl⟩, Metric.mem_closedBall, dist_eq_norm,
        add_sub_cancel_left, norm_smul, hu₀_norm, mul_one,
        Real.norm_of_nonneg hValid.1] at hmem
      exact hmem
    let S : ℝ := sSup I
    have hS_pos : 0 < S := lt_of_lt_of_le (by linarith : 0 < δ₀ / 2) (le_csSup hI_bdd hδ_half_mem)
    -- Glue valid curves onto [0, S)
    have hex_valid : ∀ r ∈ Set.Ico 0 S, ∃ σ ∈ I, r ≤ σ := by
      intro r hr
      obtain ⟨σ, hσI, hrσ⟩ := exists_lt_of_lt_csSup hI_ne hr.2
      exact ⟨σ, hσI, hrσ.le⟩
    let Γ : ℝ → S2 := fun r =>
      if hr : r ∈ Set.Ico 0 S then
        Classical.choose (Classical.choose_spec (hex_valid r hr)).1 r
      else p₀
    have hΓ_eq : ∀ {σ : ℝ} {γ : ℝ → S2}, Valid σ γ → ∀ r ∈ Set.Ico 0 S, r ≤ σ → Γ r = γ r := by
      intro σ γ hV r hr hrσ
      dsimp only [Γ]
      rw [dif_pos hr]
      let σ' := Classical.choose (hex_valid r hr)
      have hσ'_spec := Classical.choose_spec (hex_valid r hr)
      let γ' := Classical.choose hσ'_spec.1
      have hV' : Valid σ' γ' := Classical.choose_spec hσ'_spec.1
      exact huniq hV' hV r ⟨hr.1, le_min hσ'_spec.2 hrσ⟩
    have hΓ_U1 : ∀ r ∈ Set.Ico 0 S, Γ r ∈ U₁ := by
      intro r hr
      obtain ⟨σ, ⟨γ, hV⟩, hrσ⟩ := hex_valid r hr
      rw [hΓ_eq hV r hr hrσ]
      exact hV.2.2.1 r ⟨hr.1, hrσ⟩
    have hΓ_F : ∀ r ∈ Set.Ico 0 S, F_B (Γ r) = F_B p₀ + r • u₀ := by
      intro r hr
      obtain ⟨σ, ⟨γ, hV⟩, hrσ⟩ := hex_valid r hr
      rw [hΓ_eq hV r hr hrσ]
      exact hV.2.2.2.1 r ⟨hr.1, hrσ⟩
    have hΓ_N : ∀ r ∈ Set.Ico 0 S, N_B (Γ r) = N_B p₀ := by
      intro r hr
      obtain ⟨σ, ⟨γ, hV⟩, hrσ⟩ := hex_valid r hr
      rw [hΓ_eq hV r hr hrσ]
      exact hV.2.2.2.2.1 r ⟨hr.1, hrσ⟩
    have hΓ_tr : ∀ r ∈ Set.Ico 0 S, (trB B (Γ r))⁻¹ = (trB B p₀)⁻¹ + α₀ * r := by
      intro r hr
      obtain ⟨σ, ⟨γ, hV⟩, hrσ⟩ := hex_valid r hr
      rw [hΓ_eq hV r hr hrσ]
      exact hV.2.2.2.2.2.1 r ⟨hr.1, hrσ⟩
    have hΓ_lip : ∀ r₁ ∈ Set.Ico 0 S, ∀ r₂ ∈ Set.Ico 0 S, dist (Γ r₁) (Γ r₂) ≤ L * |r₁ - r₂| := by
      intro r₁ hr₁ r₂ hr₂
      let rmax := max r₁ r₂
      have hrmax : rmax ∈ Set.Ico 0 S := ⟨hr₁.1.trans (le_max_left _ _), max_lt hr₁.2 hr₂.2⟩
      obtain ⟨σ, ⟨γ, hV⟩, hσ⟩ := hex_valid rmax hrmax
      rw [hΓ_eq hV r₁ hr₁ ((le_max_left _ _).trans hσ),
        hΓ_eq hV r₂ hr₂ ((le_max_right _ _).trans hσ)]
      exact hV.2.2.2.2.2.2 r₁ ⟨hr₁.1, (le_max_left _ _).trans hσ⟩
        r₂ ⟨hr₂.1, (le_max_right _ _).trans hσ⟩
    -- Take Cauchy limit q_end = lim_{r ↑ S} Γ r in compact S2
    let rseq : ℕ → ℝ := fun k => S - S / (k + 2 : ℝ)
    have hrseq_mem : ∀ k : ℕ, rseq k ∈ Set.Ico 0 S := by
      intro k
      have hpos : (0 : ℝ) < k + 2 := by positivity
      have hle : S / (k + 2 : ℝ) ≤ S := div_le_self hS_pos.le (by linarith : (1 : ℝ) ≤ k + 2)
      exact ⟨by dsimp only [rseq]; linarith, by dsimp only [rseq]; linarith [div_pos hS_pos hpos]⟩
    have hrseq_tend : Tendsto rseq atTop (nhds S) := by
      have h0 : Tendsto (fun k : ℕ => S / (k + 2 : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [rseq] using tendsto_const_nhds.sub h0
    have hS2_comp : IsCompact (Set.univ : Set S2) := isCompact_univ
    obtain ⟨q_end, -, hq_end_tend⟩ := hS2_comp.tendsto_subseq (fun k => Set.mem_univ (Γ (rseq k)))
    -- Actually since hcauchy, the full sequence and the left limit tend to q_end!
    rcases hq_end_tend with ⟨φ, hφ_mono, hφ_tend⟩
    have hΓ_lim : ∀ ε > 0, ∃ η > 0, ∀ r ∈ Set.Ico 0 S, S - η < r → dist (Γ r) q_end < ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hφ_tend) (ε / 2) (by linarith)
      obtain ⟨K', hK'⟩ := (Metric.tendsto_atTop.mp (hrseq_tend.comp hφ_mono.tendsto_atTop))
        (ε / (4 * (L + 1))) (div_pos hε (by linarith))
      let k₀ : ℕ := max K K'
      have hd1 : dist (Γ (rseq (φ k₀))) q_end < ε / 2 := hK k₀ (le_max_left _ _)
      have hd2 : |rseq (φ k₀) - S| < ε / (4 * (L + 1)) := by
        simpa [Real.dist_eq] using hK' k₀ (le_max_right _ _)
      refine ⟨ε / (4 * (L + 1)), div_pos hε (by linarith), fun r hr hSr => ?_⟩
      have htri : dist (Γ r) q_end ≤ dist (Γ r) (Γ (rseq (φ k₀))) + dist (Γ (rseq (φ k₀))) q_end :=
        dist_triangle _ _ _
      have hlip := hΓ_lip r hr (rseq (φ k₀)) (hrseq_mem (φ k₀))
      have hdiff : |r - rseq (φ k₀)| < ε / (2 * (L + 1)) := by
        have h1 : |r - S| < ε / (4 * (L + 1)) := by
          rw [abs_of_neg (by linarith [hr.2])]; linarith
        have h2 : |r - rseq (φ k₀)| ≤ |r - S| + |rseq (φ k₀) - S| := by
          have : r - rseq (φ k₀) = (r - S) - (rseq (φ k₀) - S) := by ring
          rw [this]
          exact abs_sub _ _
        have hsum : ε / (4 * (L + 1)) + ε / (4 * (L + 1)) = ε / (2 * (L + 1)) := by
          have hpos : (0 : ℝ) < L + 1 := by linarith
          field_simp [hpos.ne']
          ring
        linarith
      have hmul : L * |r - rseq (φ k₀)| ≤ L * (ε / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hdiff.le hL_nn
      have hlt : L * (ε / (2 * (L + 1))) < ε / 2 := by
        have hpos : 0 < 2 * (L + 1) := by linarith
        rw [mul_div_assoc', div_lt_iff₀ hpos]
        nlinarith
      linarith
    -- Compute F_B q_end, N_B q_end, and trB B q_end ≠ 0 by continuity along the subsequence φ
    have hFq_end : F_B q_end = F_B p₀ + S • u₀ := by
      have h1 : Tendsto (fun k => F_B (Γ (rseq (φ k)))) atTop (nhds (F_B q_end)) :=
        (hF_c1.continuous.tendsto q_end).comp hφ_tend
      have h2 : Tendsto (fun k => F_B p₀ + (rseq (φ k)) • u₀) atTop (nhds (F_B p₀ + S • u₀)) :=
        tendsto_const_nhds.add ((hrseq_tend.comp hφ_mono.tendsto_atTop).smul_const u₀)
      have heq : (fun k => F_B (Γ (rseq (φ k)))) = fun k => F_B p₀ + (rseq (φ k)) • u₀ :=
        funext fun k => hΓ_F _ (hrseq_mem (φ k))
      rw [heq] at h1
      exact tendsto_nhds_unique h1 h2
    have hNq_end : N_B q_end = N_B p₀ := by
      have h1 : Tendsto (fun k => N_B (Γ (rseq (φ k)))) atTop (nhds (N_B q_end)) :=
        (hN_c1.continuous.tendsto q_end).comp hφ_tend
      have heq : (fun k => N_B (Γ (rseq (φ k)))) = fun _ => N_B p₀ :=
        funext fun k => hΓ_N _ (hrseq_mem (φ k))
      rw [heq] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have htr_q_end_ne : trB B q_end ≠ 0 := by
      have h1 : Tendsto (fun k => trB B (Γ (rseq (φ k))) * ((trB B p₀)⁻¹ + α₀ * rseq (φ k)))
          atTop (nhds (trB B q_end * ((trB B p₀)⁻¹ + α₀ * S))) :=
        ((continuous_trB_of_isC2 hB_c2).continuousAt.tendsto.comp hφ_tend).mul
          (tendsto_const_nhds.add (tendsto_const_nhds.mul (hrseq_tend.comp hφ_mono.tendsto_atTop)))
      have heq : (fun k => trB B (Γ (rseq (φ k))) * ((trB B p₀)⁻¹ + α₀ * rseq (φ k))) =
          fun _ => (1 : ℝ) := by
        ext k
        rw [← hΓ_tr _ (hrseq_mem (φ k))]
        exact mul_inv_cancel₀ (hΓ_U1 _ (hrseq_mem (φ k))).2
      rw [heq] at h1
      have hprod : trB B q_end * ((trB B p₀)⁻¹ + α₀ * S) = 1 :=
        tendsto_nhds_unique h1 tendsto_const_nhds
      intro h0
      rw [h0, zero_mul] at hprod
      norm_num at hprod
    -- Show q_end ∉ U₁ (else extend past S!)
    have hq_end_not_U1 : q_end ∉ U₁ := by
      intro hq_end_U1
      obtain ⟨Vq, uq, δq, αq, γq, hVq_open, hq_Vq, huq_norm, -, hδq_pos, hγq_0,
        hγq_U1, hγq_F, hγq_N, hγq_tr, hγq_lip, hVq_fib⟩ :=
        local_ruling_of_mem_U1 hB_c2 hB_sa hF_c3 hN_c2 hF_iso hN_unit hWeing hdet0
          hL_nn hL_bound hq_end_U1.1 hq_end_U1.2
      obtain ⟨εq, hεq_pos, hball_Vq⟩ := Metric.isOpen_iff.mp hVq_open q_end hq_Vq
      obtain ⟨η₀, hη₀_pos, hη₀_lim⟩ := hΓ_lim εq hεq_pos
      let η : ℝ := min (min η₀ S) (δq / 2)
      have hη_pos : 0 < η := lt_min (lt_min hη₀_pos hS_pos) (by linarith)
      have hΓ_in_Vq : ∀ r ∈ Set.Ioo (S - η) S, Γ r ∈ Vq := by
        intro r hr
        have hrI : r ∈ Set.Ico 0 S := ⟨by linarith [hr.1, min_le_right η₀ S, min_le_left (min η₀ S) (δq / 2)], hr.2⟩
        have hSr : S - η₀ < r := by
          linarith [hr.1, min_le_left η₀ S, min_le_left (min η₀ S) (δq / 2)]
        exact hball_Vq (hη₀_lim r hrI hSr)
      -- At r₁ = S - η/2, relate uq and u₀
      let r₁ : ℝ := S - η / 2
      have hr₁_Ioo : r₁ ∈ Set.Ioo (S - η) S := by dsimp only [r₁]; constructor <;> linarith
      have hr₁_Ico : r₁ ∈ Set.Ico 0 S :=
        ⟨by linarith [hr₁_Ioo.1, min_le_right η₀ S, min_le_left (min η₀ S) (δq / 2)], hr₁_Ioo.2⟩
      obtain ⟨s₁, hs₁, hΓr₁⟩ := hVq_fib (Γ r₁) (hΓ_in_Vq r₁ hr₁_Ioo) ((hΓ_N r₁ hr₁_Ico).trans hNq_end.symm)
      have hrel1 : (r₁ - S) • u₀ = s₁ • uq := by
        have h1 := hΓ_F r₁ hr₁_Ico
        rw [hΓr₁, hγq_F s₁ hs₁, hFq_end] at h1
        have h2 : F_B p₀ + S • u₀ + s₁ • uq - (F_B p₀ + S • u₀) =
            F_B p₀ + r₁ • u₀ - (F_B p₀ + S • u₀) := by rw [h1]
        have hL : F_B p₀ + S • u₀ + s₁ • uq - (F_B p₀ + S • u₀) = s₁ • uq := by abel
        have hR : F_B p₀ + r₁ • u₀ - (F_B p₀ + S • u₀) = (r₁ - S) • u₀ := by
          rw [add_sub_add_left_eq_sub, ← sub_smul]
        rw [hL, hR] at h2
        exact h2.symm
      have hr₁S_ne : r₁ - S ≠ 0 := by dsimp only [r₁]; linarith
      have hs₁_ne : s₁ ≠ 0 := by
        intro h0; rw [h0, zero_smul, smul_eq_zero] at hrel1
        rcases hrel1 with h | h
        · exact hr₁S_ne h
        · rw [h, norm_zero] at hu₀_norm; norm_num at hu₀_norm
      let ε_sign : ℝ := (r₁ - S) / s₁
      have huq_eq : uq = ε_sign • u₀ := by
        have h1 := congr_arg (fun z : E3 => s₁⁻¹ • z) hrel1
        simp only [smul_smul, inv_mul_cancel₀ hs₁_ne, one_smul] at h1
        rw [← h1]
        dsimp only [ε_sign]
        rw [div_eq_inv_mul]
      have hε_sq : ε_sign ^ 2 = 1 := by
        have h1 : ‖uq‖ = |ε_sign| * ‖u₀‖ := by rw [huq_eq, norm_smul, Real.norm_eq_abs]
        rw [huq_norm, hu₀_norm, mul_one] at h1
        have h2 : |ε_sign| ^ 2 = 1 := by rw [← h1]; norm_num
        rwa [sq_abs] at h2
      -- On (S - η, S), Γ r = γq (ε_sign * (r - S))
      have hagree : ∀ r ∈ Set.Ioo (S - η) S, Γ r = γq (ε_sign * (r - S)) := by
        intro r hr
        have hrI : r ∈ Set.Ico 0 S :=
          ⟨by linarith [hr.1, min_le_right η₀ S, min_le_left (min η₀ S) (δq / 2)], hr.2⟩
        obtain ⟨sr, hsr, hΓr⟩ := hVq_fib (Γ r) (hΓ_in_Vq r hr) ((hΓ_N r hrI).trans hNq_end.symm)
        have hrel : (r - S) • u₀ = sr • uq := by
          have h1 := hΓ_F r hrI
          rw [hΓr, hγq_F sr hsr, hFq_end] at h1
          have h2 : F_B p₀ + S • u₀ + sr • uq - (F_B p₀ + S • u₀) =
              F_B p₀ + r • u₀ - (F_B p₀ + S • u₀) := by rw [h1]
          have hL : F_B p₀ + S • u₀ + sr • uq - (F_B p₀ + S • u₀) = sr • uq := by abel
          have hR : F_B p₀ + r • u₀ - (F_B p₀ + S • u₀) = (r - S) • u₀ := by
            rw [add_sub_add_left_eq_sub, ← sub_smul]
          rw [hL, hR] at h2
          exact h2.symm
        rw [huq_eq, smul_smul] at hrel
        have hcoeff : r - S = sr * ε_sign := by
          have hsub : ((r - S) - sr * ε_sign) • u₀ = 0 := by
            rw [sub_smul, hrel, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right
            (fun h0 => by rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm))
        have hsr_eq : sr = ε_sign * (r - S) := by
          calc sr = sr * (ε_sign ^ 2) := by rw [hε_sq, mul_one]
            _ = ε_sign * (sr * ε_sign) := by ring
            _ = ε_sign * (r - S) := by rw [← hcoeff]
        rwa [← hsr_eq]
      -- Match affine 1/trB coefficients using two points r₁ = S - η/2 and r₂ = S - η/4
      let r₂ : ℝ := S - η / 4
      have hr₂_Ioo : r₂ ∈ Set.Ioo (S - η) S := by dsimp only [r₂]; constructor <;> linarith
      have hr₂_Ico : r₂ ∈ Set.Ico 0 S :=
        ⟨by linarith [hr₂_Ioo.1, min_le_right η₀ S, min_le_left (min η₀ S) (δq / 2)], hr₂_Ioo.2⟩
      have hε_abs : |ε_sign| = 1 := by
        have h1 : |ε_sign| ^ 2 = 1 := by rwa [sq_abs]
        nlinarith [abs_nonneg ε_sign]
      have harg_mem : ∀ r : ℝ, |r - S| ≤ η / 2 → ε_sign * (r - S) ∈ Set.Ioo (-δq) δq := by
        intro r hr
        rw [Set.mem_Ioo, ← abs_lt, abs_mul, hε_abs, one_mul]
        have hle : η ≤ δq / 2 := min_le_right _ _
        linarith
      have htr1 : (trB B p₀)⁻¹ + α₀ * r₁ = (trB B q_end)⁻¹ + αq * (ε_sign * (r₁ - S)) := by
        rw [← hΓ_tr r₁ hr₁_Ico, hagree r₁ hr₁_Ioo]
        exact hγq_tr _ (harg_mem r₁ (by dsimp only [r₁]; rw [show S - η / 2 - S = -(η / 2) by ring, abs_neg, abs_of_pos (by linarith)]))
      have htr2 : (trB B p₀)⁻¹ + α₀ * r₂ = (trB B q_end)⁻¹ + αq * (ε_sign * (r₂ - S)) := by
        rw [← hΓ_tr r₂ hr₂_Ico, hagree r₂ hr₂_Ioo]
        exact hγq_tr _ (harg_mem r₂ (by dsimp only [r₂]; rw [show S - η / 4 - S = -(η / 4) by ring, abs_neg, abs_of_pos (by linarith)]; linarith))
      have hα_match : αq * ε_sign = α₀ := by
        have hsub : α₀ * (r₂ - r₁) = (αq * ε_sign) * (r₂ - r₁) := by linarith
        have hne : r₂ - r₁ ≠ 0 := by dsimp only [r₁, r₂]; linarith
        exact (mul_right_cancel₀ hne hsub).symm
      have hβ_match : (trB B q_end)⁻¹ = (trB B p₀)⁻¹ + α₀ * S := by
        have : αq * (ε_sign * (r₁ - S)) = α₀ * (r₁ - S) := by
          rw [← mul_assoc, hα_match]
        linarith
      -- Define glued curve Γ_ext on [0, S + η / 2]
      let σ_ext : ℝ := S + η / 2
      let Γ_ext : ℝ → S2 := fun r => if r < S then Γ r else γq (ε_sign * (r - S))
      have hΓ_ext_dist_q_end : ∀ r ∈ Set.Ico 0 S, dist (Γ r) q_end ≤ L * (S - r) := by
        intro r hr
        have h1 : Tendsto (fun k => dist (Γ r) (Γ (rseq (φ k)))) atTop (nhds (dist (Γ r) q_end)) :=
          (continuous_const.dist continuous_id).continuousAt.tendsto.comp hφ_tend
        have h2 : Tendsto (fun k => L * |r - rseq (φ k)|) atTop (nhds (L * |r - S|)) :=
          tendsto_const_nhds.mul ((tendsto_const_nhds.sub (hrseq_tend.comp hφ_mono.tendsto_atTop)).abs)
        have hle := le_of_tendsto_of_tendsto h1 h2
          (Eventually.of_forall fun k => hΓ_lip r hr (rseq (φ k)) (hrseq_mem (φ k)))
        rwa [abs_of_neg (by linarith [hr.2]), neg_sub] at hle
      have hValid_ext : Valid σ_ext Γ_ext := by
        refine ⟨by dsimp only [σ_ext]; linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [Γ_ext]
          rw [if_pos hS_pos]
          have h0I : (0 : ℝ) ∈ Set.Ico 0 S := ⟨le_rfl, hS_pos⟩
          obtain ⟨σ, ⟨γ, hV⟩, h0σ⟩ := hex_valid 0 h0I
          rw [hΓ_eq hV 0 h0I h0σ]
          exact hV.2.1
        · intro r hr
          dsimp only [Γ_ext]
          split_ifs with hlt
          · exact hΓ_U1 r ⟨hr.1, hlt⟩
          · push Not at hlt
            exact hγq_U1 _ (harg_mem r (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr; linarith [hr.2]))
        · intro r hr
          dsimp only [Γ_ext]
          split_ifs with hlt
          · exact hΓ_F r ⟨hr.1, hlt⟩
          · push Not at hlt
            rw [hγq_F _ (harg_mem r (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr; linarith [hr.2])),
              hFq_end, huq_eq, smul_smul]
            have hcoeff : ε_sign * (r - S) * ε_sign = r - S := by
              have : ε_sign * (r - S) * ε_sign = ε_sign ^ 2 * (r - S) := by ring
              rw [this, hε_sq, one_mul]
            rw [hcoeff, sub_smul]
            abel
        · intro r hr
          dsimp only [Γ_ext]
          split_ifs with hlt
          · exact hΓ_N r ⟨hr.1, hlt⟩
          · push Not at hlt
            rw [hγq_N _ (harg_mem r (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr; linarith [hr.2])),
              hNq_end]
        · intro r hr
          dsimp only [Γ_ext]
          split_ifs with hlt
          · exact hΓ_tr r ⟨hr.1, hlt⟩
          · push Not at hlt
            rw [hγq_tr _ (harg_mem r (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr; linarith [hr.2])),
              hβ_match, ← mul_assoc, hα_match]
            ring
        · intro r₁ hr₁ r₂ hr₂
          dsimp only [Γ_ext]
          by_cases h1 : r₁ < S <;> by_cases h2 : r₂ < S <;> simp only [h1, h2, ↓reduceIte]
          · exact hΓ_lip r₁ ⟨hr₁.1, h1⟩ r₂ ⟨hr₂.1, h2⟩
          · push Not at h2
            have ha2 : ε_sign * (r₂ - S) ∈ Set.Ioo (-δq) δq :=
              harg_mem r₂ (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr₂; linarith [hr₂.2])
            have ha0 : (0 : ℝ) ∈ Set.Ioo (-δq) δq := by constructor <;> linarith
            have hd1 := hΓ_ext_dist_q_end r₁ ⟨hr₁.1, h1⟩
            have hd2 := hγq_lip 0 ha0 (ε_sign * (r₂ - S)) ha2
            rw [hγq_0, zero_sub, abs_neg, abs_mul, hε_abs, one_mul,
              abs_of_nonneg (by linarith : 0 ≤ r₂ - S)] at hd2
            have htri := dist_triangle (Γ r₁) q_end (γq (ε_sign * (r₂ - S)))
            rw [abs_of_neg (by linarith : r₁ - r₂ < 0)]
            linarith
          · push Not at h1
            have ha1 : ε_sign * (r₁ - S) ∈ Set.Ioo (-δq) δq :=
              harg_mem r₁ (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr₁; linarith [hr₁.2])
            have ha0 : (0 : ℝ) ∈ Set.Ioo (-δq) δq := by constructor <;> linarith
            have hd1 := hγq_lip (ε_sign * (r₁ - S)) ha1 0 ha0
            rw [hγq_0, sub_zero, abs_mul, hε_abs, one_mul,
              abs_of_nonneg (by linarith : 0 ≤ r₁ - S)] at hd1
            have hd2 := hΓ_ext_dist_q_end r₂ ⟨hr₂.1, h2⟩
            rw [dist_comm] at hd2
            have htri := dist_triangle (γq (ε_sign * (r₁ - S))) q_end (Γ r₂)
            rw [abs_of_nonneg (by linarith : 0 ≤ r₁ - r₂)]
            linarith
          · push Not at h1 h2
            have ha1 : ε_sign * (r₁ - S) ∈ Set.Ioo (-δq) δq :=
              harg_mem r₁ (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr₁; linarith [hr₁.2])
            have ha2 : ε_sign * (r₂ - S) ∈ Set.Ioo (-δq) δq :=
              harg_mem r₂ (by rw [abs_of_nonneg (by linarith)]; dsimp only [σ_ext] at hr₂; linarith [hr₂.2])
            have hd := hγq_lip (ε_sign * (r₁ - S)) ha1 (ε_sign * (r₂ - S)) ha2
            have hsub : ε_sign * (r₁ - S) - ε_sign * (r₂ - S) = ε_sign * (r₁ - r₂) := by ring
            rw [hsub, abs_mul, hε_abs, one_mul] at hd
            exact hd
      have hle_S : σ_ext ≤ S := le_csSup hI_bdd ⟨Γ_ext, hValid_ext⟩
      dsimp only [σ_ext] at hle_S
      linarith
    -- Since q_end ∉ U₁ and trB B q_end ≠ 0, we have F_B q_end ∉ interior K_B!
    have hq_end_not_int : F_B q_end ∉ interior K_B := fun hint => hq_end_not_U1 ⟨hint, htr_q_end_ne⟩
    have hdot0 : inner ℝ (F_B q_end - F_B p₀) (N_B q_end) = 0 := by
      rw [hFq_end, hNq_end, add_sub_cancel_left, inner_smul_left, hu₀_orth, mul_zero]
    exact inner_sub_interior_ne_zero_of_not_mem_interior hF_c1 hF_iso hN_unit hp₀_int q_end hq_end_not_int hdot0
  · -- Case 1: U₁ = ∅, so B = 0 on all of U.
    have htr0_U : ∀ p ∈ U, trB B p = 0 := fun p hp => by
      by_contra hne; exact hU₁_ne ⟨p, hp, hne⟩
    have hB0_U : ∀ p ∈ U, B p = 0 := fun p hp =>
      endom_eq_zero_of_det_zero_tr_zero hB_sa p (hdet0 p hp) (htr0_U p hp)
    have : LocallyConnectedSpace S2 := locallyConnectedSpace_S2
    have : ConnectedSpace S2 := connectedSpace_S2
    let W : Set S2 := connectedComponentIn U p_target
    have hW_open : IsOpen W := hU_open.connectedComponentIn
    have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
    have hp_W : p_target ∈ W := mem_connectedComponentIn hp_init
    have hW_sub_U : W ⊆ U := connectedComponentIn_subset U p_target
    -- W ≠ univ because some point maps outside interior K_B
    obtain ⟨p_out, hp_out⟩ := exists_not_mem_interior_closedConvexHull hF_c1.continuous
    have hp_out_not_W : p_out ∉ W := fun h => hp_out (hW_sub_U h)
    -- Therefore frontier W is nonempty
    have hfr_ne : (frontier W).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hW_closed : IsClosed W := by
        rw [← closure_eq_iff_isClosed]
        apply Set.Subset.antisymm _ subset_closure
        intro x hx
        by_contra hxW
        have hmem : x ∈ frontier W := ⟨hx, by rwa [hW_open.interior_eq]⟩
        rw [hemp] at hmem
        exact hmem
      have hclopen : IsClopen W := ⟨hW_closed, hW_open⟩
      have huniv : W = Set.univ := hclopen.eq_univ ⟨p_target, hp_W⟩
      exact hp_out_not_W (by rw [huniv]; trivial)
    obtain ⟨q, hq_cl, hq_not_intW⟩ := hfr_ne
    have hq_not_W : q ∉ W := by rwa [hW_open.interior_eq] at hq_not_intW
    have hq_not_U : q ∉ U := by
      intro hqU
      let Wq : Set S2 := connectedComponentIn U q
      have hWq_open : IsOpen Wq := hU_open.connectedComponentIn
      have hq_Wq : q ∈ Wq := mem_connectedComponentIn hqU
      obtain ⟨r, hr_Wq, hr_W⟩ := mem_closure_iff.mp hq_cl Wq hWq_open hq_Wq
      have hsub : Wq ⊆ W := by
        have hconn_u : IsPreconnected (W ∪ Wq) :=
          hW_conn.union r hr_W hr_Wq isPreconnected_connectedComponentIn
        have hsub_u : W ∪ Wq ⊆ U := Set.union_subset hW_sub_U (connectedComponentIn_subset U q)
        exact Set.subset_union_right.trans (hconn_u.subset_connectedComponentIn (Or.inl hp_W) hsub_u)
      exact hq_not_W (hsub hq_Wq)
    -- N_B is constant on W
    have hN_const_W : ∀ p ∈ W, N_B p = N_B p_target := by
      intro p hp
      refine eq_const_of_mfderiv_eq_zero_on_isOpen_isPreconnected hN_c1 hW_open hW_conn
        (fun r hr => ?_) hp_W hp
      ext v
      rw [hWeing r v, hB0_U r (hW_sub_U hr), zero_apply, map_zero]
      rfl
    -- p ↦ (inner ℝ (F_B p) (N_B p_target)) • N_B p_target is constant on W
    let G : S2 → E3 := fun p => (inner ℝ (F_B p) (N_B p_target)) • N_B p_target
    have hG_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 G := by
      let L_proj : E3 →L[ℝ] E3 := (innerSL ℝ (N_B p_target)).smulRight (N_B p_target)
      have hG_eq : G = L_proj ∘ F_B := by
        ext p
        simp only [G, L_proj, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rw [real_inner_comm]
      rw [hG_eq]
      exact ((L_proj.contDiff (n := (1 : ℕ∞))).contMDiff).comp hF_c1
    have hG_const_W : ∀ p ∈ W, G p = G p_target := by
      intro p hp
      refine eq_const_of_mfderiv_eq_zero_on_isOpen_isPreconnected hG_c1 hW_open hW_conn
        (fun r hr => ?_) hp_W hp
      let L_proj : E3 →L[ℝ] E3 := (innerSL ℝ (N_B p_target)).smulRight (N_B p_target)
      have hG_eq : G = L_proj ∘ F_B := by
        ext x
        simp only [G, L_proj, Function.comp_apply, ContinuousLinearMap.smulRight_apply,
          innerSL_apply_apply]
        rw [real_inner_comm]
      rw [hG_eq]
      have h1 := mfderiv_comp (I := 𝓡 2) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, E3)) r
        (((L_proj.contDiff (n := (1 : ℕ∞))).contMDiff (F_B r)).mdifferentiableAt one_ne_zero)
        ((hF_c1 r).mdifferentiableAt one_ne_zero)
      rw [h1]
      ext v
      have hLp : mfderiv 𝓘(ℝ, E3) 𝓘(ℝ, E3) L_proj (F_B r) = L_proj := by
        rw [mfderiv_eq_fderiv]; exact L_proj.hasFDerivAt.fderiv
      rw [ContinuousLinearMap.comp_apply, hLp]
      change inner ℝ (N_B p_target) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B r v) • N_B p_target = 0
      rw [← hN_const_W r hr, (hN_unit r).2 v, zero_smul]
    -- By continuity at q ∈ closure W, N_B q = N_B p_target and G q = G p_target
    have hNq : N_B q = N_B p_target := by
      have hcl : IsClosed {p : S2 | N_B p = N_B p_target} :=
        isClosed_eq hN_c1.continuous continuous_const
      exact closure_minimal hN_const_W hcl hq_cl
    have hGq : G q = G p_target := by
      have hcl : IsClosed {p : S2 | G p = G p_target} :=
        isClosed_eq hG_c1.continuous continuous_const
      exact closure_minimal hG_const_W hcl hq_cl
    have hdot0 : inner ℝ (F_B q - F_B p_target) (N_B q) = 0 := by
      rw [hNq, inner_sub_left]
      have h1 := congr_arg (fun z : E3 => inner ℝ z (N_B p_target)) hGq
      dsimp only [G] at h1
      rw [inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq, (hN_unit p_target).1] at h1
      simp at h1
      linarith
    exact inner_sub_interior_ne_zero_of_not_mem_interior hF_c1 hF_iso hN_unit hp_init q hq_not_U hdot0

end Section5_MainProof

end OMA.P_mo_283568_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H2_R1.H2 :=
  OMA.P_mo_283568_R1_H2_R1_H2_R1_H2.flat_region_interior_exclusion

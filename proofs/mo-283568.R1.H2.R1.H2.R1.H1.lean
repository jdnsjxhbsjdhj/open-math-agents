import OMAReductions.R_mo_283568_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H2_R1_H1

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1 OMA.R_mo_283568_R1_H2_R1_H2_R1
open Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-! ### Basic sphere, chart, and linear-algebra helpers -/

private lemma fact_finrank_E3 : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨by simp [E3]⟩

private lemma extChartAt_source_S2 (p : S2) :
    (extChartAt (𝓡 2) p).source = {-p}ᶜ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  rw [extChartAt_source]
  exact stereographic'_source (-p)

private lemma extChartAt_target_S2 (p : S2) :
    (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  rw [extChartAt_target, modelWithCornersSelf_coe, Set.range_id, Set.inter_univ]
  exact stereographic'_target (-p)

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

private lemma isConnected_S2_compl_finite {Q : Set S2} (hQ : Q.Finite) :
    IsConnected Qᶜ := by
  by_cases hne : Q.Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    let e := extChartAt (𝓡 2) (-q₀)
    have he_src : e.source = {q₀}ᶜ := by
      dsimp only [e]
      rw [extChartAt_source_S2 (-q₀), neg_neg]
    have he_tgt : e.target = Set.univ := extChartAt_target_S2 (-q₀)
    let S : Set E2 := e '' (Q \ {q₀})
    have hS_cnt : S.Countable := (hQ.sdiff).image e |>.countable
    have hrank2 : (1 : Cardinal) < Module.rank ℝ E2 := by
      rw [← Module.finrank_eq_rank]
      have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hfin]
      norm_num
    have hSc_conn : IsConnected Sᶜ := hS_cnt.isConnected_compl_of_one_lt_rank hrank2
    have hcont : ContinuousOn e.symm Sᶜ := by
      have h1 : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm (-q₀)
      rw [he_tgt] at h1
      exact h1.mono (Set.subset_univ _)
    have himg_eq : e.symm '' Sᶜ = Qᶜ := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hmem_src : e.symm y ∈ e.source := e.map_target (by rw [he_tgt]; trivial)
        rw [he_src] at hmem_src
        have hne_q0 : e.symm y ≠ q₀ := by simpa using hmem_src
        intro hmemQ
        apply hy
        refine ⟨e.symm y, ⟨hmemQ, hne_q0⟩, ?_⟩
        exact e.right_inv (by rw [he_tgt]; trivial)
      · intro hx
        have hne_q0 : x ≠ q₀ := fun h => hx (h ▸ hq₀)
        have hx_src : x ∈ e.source := by rw [he_src]; simpa using hne_q0
        refine ⟨e x, ?_, e.left_inv hx_src⟩
        rintro ⟨q, ⟨hqQ, hq_ne⟩, hqe⟩
        have hq_src : q ∈ e.source := by rw [he_src]; simpa using hq_ne
        have hqx : q = x := by
          have := congr_arg e.symm hqe
          rwa [e.left_inv hq_src, e.left_inv hx_src] at this
        exact hx (hqx ▸ hqQ)
    rw [← himg_eq]
    exact hSc_conn.image e.symm hcont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.compl_empty]
    exact isConnected_S2_univ

private lemma contDiffAt_comp_extChartAt_symm_E3
    {G : S2 → E3} {m : ℕ∞} (hG : ContMDiff (𝓡 2) 𝓘(ℝ, E3) m G) (p₀ : S2)
    {y : E2} (hy : y ∈ (extChartAt (𝓡 2) p₀).target) :
    ContDiffAt ℝ m (G ∘ (extChartAt (𝓡 2) p₀).symm) y := by
  have h1 : ContMDiffOn (𝓡 2) (𝓡 2) m (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀).target :=
    contMDiffOn_extChartAt_symm p₀
  have h2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) m (G ∘ (extChartAt (𝓡 2) p₀).symm)
      (extChartAt (𝓡 2) p₀).target := hG.comp_contMDiffOn h1
  have h3 : ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) m (G ∘ (extChartAt (𝓡 2) p₀).symm) y :=
    (h2 y hy).contMDiffAt ((isOpen_extChartAt_target p₀).mem_nhds hy)
  exact contMDiffAt_iff_contDiffAt.mp h3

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

private lemma mem_orth_eq_smul_unit_of_inj
    {p : S2} (L : TangentSpace (𝓡 2) p →L[ℝ] E3)
    (hL_inj : Function.Injective L)
    {n z : E3} (hn_norm : ‖n‖ = 1)
    (hn_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ n (L v) = 0)
    (hz_orth : ∀ v : TangentSpace (𝓡 2) p, inner ℝ z (L v) = 0) :
    z = (inner ℝ z n) • n := by
  let W : Submodule ℝ E3 := LinearMap.range L.toLinearMap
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

/-- Radial projection from the punctured space `ℝ³ \ {0}` onto `S²` is smooth. -/
private def nzOpens : TopologicalSpace.Opens E3 := ⟨{y : E3 | y ≠ 0}, isOpen_ne⟩

private noncomputable def radProjOpen (y : nzOpens) : S2 :=
  ⟨‖(y : E3)‖⁻¹ • (y : E3), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)⟩

private lemma contMDiff_radProjOpen (m : ℕ∞) :
    ContMDiff 𝓘(ℝ, E3) (𝓡 2) m radProjOpen := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  let ρ : nzOpens → E3 := fun y => ‖(y : E3)‖⁻¹ • (y : E3)
  have hρ_mem : ∀ y : nzOpens, ρ y ∈ Metric.sphere (0 : E3) 1 := fun y => by
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [ρ]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr y.2)
  have hρ_md : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, E3) m ρ := by
    intro y
    refine (contMDiffAt_subtype_iff (U := nzOpens) (f := fun w : E3 => ‖w‖⁻¹ • w)).mpr ?_
    rw [contMDiffAt_iff_contDiffAt]
    have hnorm : ContDiffAt ℝ m (fun w : E3 => ‖w‖) (y : E3) :=
      contDiffAt_id.norm ℝ y.2
    have hinv : ContDiffAt ℝ m (fun w : E3 => ‖w‖⁻¹) (y : E3) :=
      hnorm.inv (norm_ne_zero_iff.mpr y.2)
    exact hinv.smul contDiffAt_id
  exact hρ_md.codRestrict_sphere hρ_mem

private lemma contDiffAt_radialExtend {h : S2 → ℝ} {m : ℕ∞}
    (hh : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) m h) {y : E3} (hy : y ≠ 0) :
    ContDiffAt ℝ m (radialExtend h) y := by
  have hcomp : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) m (h ∘ radProjOpen) :=
    hh.comp (contMDiff_radProjOpen m)
  let y' : nzOpens := ⟨y, hy⟩
  have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) m (fun z : nzOpens => radialExtend h (z : E3)) y' := by
    have heq : (fun z : nzOpens => radialExtend h (z : E3)) = h ∘ radProjOpen := by
      funext z
      dsimp only [radialExtend, Function.comp_apply, radProjOpen]
      rw [dif_neg z.2]
    rw [heq]
    exact hcomp y'
  exact contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp h1)

private lemma mfderiv_coe_sphere_injective (p : S2) :
    Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  let e := extChartAt (𝓡 2) p
  let g : E3 → E2 := fun y => if hy : y = 0 then 0 else e (radProjOpen ⟨y, hy⟩)
  have hp_ne : (p : E3) ≠ 0 := ne_zero_of_mem_unit_sphere p
  have hp_src : p ∈ (chartAt E2 p).source := mem_chart_source E2 p
  have hg_md : ContMDiffAt 𝓘(ℝ, E3) (𝓡 2) 1 g (p : E3) := by
    let p' : nzOpens := ⟨(p : E3), hp_ne⟩
    have hrad_p : radProjOpen p' = p := by
      apply Subtype.ext
      simp [radProjOpen, p', norm_eq_of_mem_sphere p]
    have he_md : ContMDiffAt (𝓡 2) (𝓡 2) 1 e (radProjOpen p') := by
      rw [hrad_p]
      exact (contMDiffOn_extChartAt (I := 𝓡 2) (x := p) (n := 1) p hp_src).contMDiffAt
        ((chartAt E2 p).open_source.mem_nhds hp_src)
    have hcomp : ContMDiffAt 𝓘(ℝ, E3) (𝓡 2) 1 (e ∘ radProjOpen) p' :=
      he_md.comp p' ((contMDiff_radProjOpen 1) p')
    have heq : (fun z : nzOpens => g (z : E3)) = e ∘ radProjOpen := by
      funext z
      dsimp only [g, Function.comp_apply]
      rw [dif_neg z.2]
    rw [← heq] at hcomp
    exact contMDiffAt_subtype_iff.mp hcomp
  have hg_comp_eq : g ∘ (Subtype.val : S2 → E3) =ᶠ[𝓝 p] e := by
    refine Filter.Eventually.of_forall fun q => ?_
    have hq_ne : (q : E3) ≠ 0 := ne_zero_of_mem_unit_sphere q
    have hq_rad : radProjOpen ⟨(q : E3), hq_ne⟩ = q := by
      apply Subtype.ext
      simp [radProjOpen, norm_eq_of_mem_sphere q]
    dsimp only [Function.comp_apply, g]
    rw [dif_neg hq_ne, hq_rad]
  have hcoe_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p :=
    (contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞)) p).mdifferentiableAt (by simp)
  have hg_diff : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 2) g (p : E3) :=
    hg_md.mdifferentiableAt (by simp)
  have hcomp_mf : mfderiv (𝓡 2) (𝓡 2) (g ∘ (Subtype.val : S2 → E3)) p =
      (mfderiv 𝓘(ℝ, E3) (𝓡 2) g (p : E3)).comp
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p) :=
    mfderiv_comp p hg_diff hcoe_diff
  have he_mf : mfderiv (𝓡 2) (𝓡 2) e p = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) :=
    mfderiv_extChartAt_self
  have h_id : (mfderiv 𝓘(ℝ, E3) (𝓡 2) g (p : E3)).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) p) := by
    rw [← hcomp_mf, hg_comp_eq.mfderiv_eq, he_mf]
  intro u₁ u₂ hu
  have h1 : mfderiv 𝓘(ℝ, E3) (𝓡 2) g (p : E3)
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u₁) = u₁ :=
    congr_arg (fun T => T u₁) h_id
  have h2 : mfderiv 𝓘(ℝ, E3) (𝓡 2) g (p : E3)
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u₂) = u₂ :=
    congr_arg (fun T => T u₂) h_id
  rw [← h1, ← h2, hu]

private lemma inner_self_mfderiv_coe_sphere (p : S2) (u : TangentSpace (𝓡 2) p) :
    inner ℝ (p : E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u) = 0 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  have hcoe_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  let e := extChartAt (𝓡 2) p
  let y₀ : E2 := e p
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hsymm_y₀ : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
  let uE : E2 := u
  let γ : ℝ → E2 := fun t => y₀ + t • uE
  let f : ℝ → E3 := fun t => ((Subtype.val : S2 → E3) ∘ e.symm) (γ t)
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hγ_d : HasDerivAt γ uE 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const uE).const_add y₀
    rwa [one_smul] at h
  have hf_diff : DifferentiableAt ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y₀ :=
    (contDiffAt_comp_extChartAt_symm_E3 hcoe_c1 p hy₀).differentiableAt (by simp)
  let w : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) p u
  have hf_d : HasDerivAt f w 0 := by
    have hFd : HasFDerivAt ((Subtype.val : S2 → E3) ∘ e.symm)
        (fderiv ℝ ((Subtype.val : S2 → E3) ∘ e.symm) y₀) (γ 0) := by
      rw [hγ0]; exact hf_diff.hasFDerivAt
    have h1 := hFd.comp_hasDerivAt 0 hγ_d
    rwa [fderiv_comp_extChartAt_symm_self_E3 hcoe_c1 p u] at h1
  have hsq_d : HasDerivAt (fun t => inner ℝ (f t) (f t)) (2 * inner ℝ (f 0) w) 0 := by
    have h := hf_d.inner ℝ hf_d
    rw [real_inner_comm (f 0) w, ← two_mul] at h
    exact h
  have hsq_const : (fun t => inner ℝ (f t) (f t)) = fun _ => (1 : ℝ) := by
    funext t
    rw [real_inner_self_eq_norm_sq]
    have hmem := (e.symm (γ t)).2
    rw [Metric.mem_sphere, dist_zero_right] at hmem
    simp [f, hmem]
  have hsq_d0 : HasDerivAt (fun t => inner ℝ (f t) (f t)) 0 0 := by
    rw [hsq_const]; exact hasDerivAt_const 0 1
  have h0 := hsq_d.unique hsq_d0
  have hf0 : f 0 = (p : E3) := by simp [f, γ, hsymm_y₀]
  rw [hf0] at h0
  change inner ℝ (p : E3) w = 0
  linarith

/-! ### Module 1: Sard's Theorem on `S²` -/

private lemma volume_image_crit_eq_zero
    {Φ : S2 → S2} (hΦ : ContMDiff (𝓡 2) (𝓡 2) 1 Φ) (v₀ : S2) :
    let e₂ := extChartAt (𝓡 2) v₀
    let S_Φ : Set S2 := {p : S2 | ¬ Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ p)}
    volume (e₂ '' (Φ '' S_Φ ∩ e₂.source)) = 0 := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  intro e₂ S_Φ
  have hchart_zero : ∀ a : S2,
      let c := extChartAt (𝓡 2) a
      let D : Set E2 := {y : E2 | c.symm y ∈ S_Φ ∧ Φ (c.symm y) ∈ e₂.source}
      volume ((fun y => e₂ (Φ (c.symm y))) '' D) = 0 := by
    intro a c D
    let ψ : E2 → E2 := fun y => e₂ (Φ (c.symm y))
    have hc_tgt : c.target = Set.univ := extChartAt_target_S2 a
    have hc_symm_md : ∀ y : E2, ContMDiffAt (𝓡 2) (𝓡 2) 1 c.symm y := fun y =>
      (contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := 1) a y
        (by rw [hc_tgt]; trivial)).contMDiffAt
        ((isOpen_extChartAt_target a).mem_nhds (by rw [hc_tgt]; trivial))
    have he₂_md : ∀ q : S2, q ∈ e₂.source → ContMDiffAt (𝓡 2) (𝓡 2) 1 e₂ q := by
      intro q hq
      have hq' : q ∈ (chartAt E2 v₀).source := by rwa [← extChartAt_source (I := 𝓡 2)]
      exact (contMDiffOn_extChartAt (I := 𝓡 2) (x := v₀) (n := 1) q hq').contMDiffAt
        ((chartAt E2 v₀).open_source.mem_nhds hq')
    have hψ_deriv : ∀ y ∈ D, HasFDerivWithinAt ψ (fderiv ℝ ψ y) D y := by
      intro y hy
      have hψ_md : ContMDiffAt (𝓡 2) (𝓡 2) 1 ψ y :=
        (he₂_md (Φ (c.symm y)) hy.2).comp y ((hΦ (c.symm y)).comp y (hc_symm_md y))
      have hψ_diff : DifferentiableAt ℝ ψ y :=
        (contMDiffAt_iff_contDiffAt.mp hψ_md).differentiableAt (by simp)
      exact hψ_diff.hasFDerivAt.hasFDerivWithinAt
    have hψ_det : ∀ y ∈ D, (fderiv ℝ ψ y).det = 0 := by
      intro y hy
      have hc_symm_diff : MDifferentiableAt (𝓡 2) (𝓡 2) c.symm y :=
        (hc_symm_md y).mdifferentiableAt (by simp)
      have hΦ_diff : MDifferentiableAt (𝓡 2) (𝓡 2) Φ (c.symm y) :=
        (hΦ (c.symm y)).mdifferentiableAt (by simp)
      have he₂_diff : MDifferentiableAt (𝓡 2) (𝓡 2) e₂ (Φ (c.symm y)) :=
        (he₂_md (Φ (c.symm y)) hy.2).mdifferentiableAt (by simp)
      have hmf_eq : fderiv ℝ ψ y = mfderiv (𝓡 2) (𝓡 2) ψ y :=
        mfderiv_eq_fderiv.symm
      have hcomp : mfderiv (𝓡 2) (𝓡 2) ψ y =
          (mfderiv (𝓡 2) (𝓡 2) e₂ (Φ (c.symm y))).comp
            ((mfderiv (𝓡 2) (𝓡 2) Φ (c.symm y)).comp (mfderiv (𝓡 2) (𝓡 2) c.symm y)) := by
        have h1 : ψ = e₂ ∘ (Φ ∘ c.symm) := rfl
        rw [h1, mfderiv_comp y he₂_diff (hΦ_diff.comp y hc_symm_diff),
          mfderiv_comp y hΦ_diff hc_symm_diff]
        rfl
      have hnot_inj : ¬ Function.Injective (fderiv ℝ ψ y) := by
        intro hinj
        apply hy.1
        have hc_inv := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := a)
          (by rw [hc_tgt]; trivial : y ∈ (extChartAt (𝓡 2) a).target)
        simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hc_inv
        intro u₁ u₂ hu
        let w₁ := mfderiv (𝓡 2) (𝓡 2) c (c.symm y) u₁
        let w₂ := mfderiv (𝓡 2) (𝓡 2) c (c.symm y) u₂
        have hw₁ : mfderiv (𝓡 2) (𝓡 2) c.symm y w₁ = u₁ :=
          congr_arg (fun T => T u₁) hc_inv
        have hw₂ : mfderiv (𝓡 2) (𝓡 2) c.symm y w₂ = u₂ :=
          congr_arg (fun T => T u₂) hc_inv
        have hψ_eq : fderiv ℝ ψ y w₁ = fderiv ℝ ψ y w₂ := by
          rw [hmf_eq, hcomp]
          change mfderiv (𝓡 2) (𝓡 2) e₂ (Φ (c.symm y))
              (mfderiv (𝓡 2) (𝓡 2) Φ (c.symm y) (mfderiv (𝓡 2) (𝓡 2) c.symm y w₁)) =
            mfderiv (𝓡 2) (𝓡 2) e₂ (Φ (c.symm y))
              (mfderiv (𝓡 2) (𝓡 2) Φ (c.symm y) (mfderiv (𝓡 2) (𝓡 2) c.symm y w₂))
          rw [hw₁, hw₂, hu]
        have hw_eq : w₁ = w₂ := hinj hψ_eq
        rw [← hw₁, ← hw₂, hw_eq]
      rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
      intro hker
      apply hnot_inj
      exact LinearMap.ker_eq_bot.mp hker
    exact addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume hψ_deriv hψ_det
  -- Cover S2 by two charts centered at v₀ and -v₀
  let c₁ := extChartAt (𝓡 2) v₀
  let c₂ := extChartAt (𝓡 2) (-v₀)
  let D₁ : Set E2 := {y : E2 | c₁.symm y ∈ S_Φ ∧ Φ (c₁.symm y) ∈ e₂.source}
  let D₂ : Set E2 := {y : E2 | c₂.symm y ∈ S_Φ ∧ Φ (c₂.symm y) ∈ e₂.source}
  have hsub : e₂ '' (Φ '' S_Φ ∩ e₂.source) ⊆
      ((fun y => e₂ (Φ (c₁.symm y))) '' D₁) ∪ ((fun y => e₂ (Φ (c₂.symm y))) '' D₂) := by
    rintro z ⟨w, ⟨⟨p, hp, rfl⟩, hΦp⟩, rfl⟩
    by_cases hp1 : p ∈ c₁.source
    · left
      refine ⟨c₁ p, ⟨?_, ?_⟩, ?_⟩
      · rwa [c₁.left_inv hp1]
      · rwa [c₁.left_inv hp1]
      · dsimp only; rw [c₁.left_inv hp1]
    · right
      have hp_eq : p = -v₀ := by
        have hsrc : c₁.source = {-v₀}ᶜ := extChartAt_source_S2 v₀
        rw [hsrc] at hp1
        simpa using hp1
      have hp2 : p ∈ c₂.source := by
        have hsrc : c₂.source = {v₀}ᶜ := by
          dsimp only [c₂]
          rw [extChartAt_source_S2 (-v₀), neg_neg]
        rw [hsrc, hp_eq]
        simpa using (ne_neg_of_mem_unit_sphere ℝ v₀).symm
      refine ⟨c₂ p, ⟨?_, ?_⟩, ?_⟩
      · rwa [c₂.left_inv hp2]
      · rwa [c₂.left_inv hp2]
      · dsimp only; rw [c₂.left_inv hp2]
  have h01 := hchart_zero v₀
  have h02 := hchart_zero (-v₀)
  have hunion : volume (((fun y => e₂ (Φ (c₁.symm y))) '' D₁) ∪
      ((fun y => e₂ (Φ (c₂.symm y))) '' D₂)) = 0 :=
    measure_union_null h01 h02
  exact measure_mono_null hsub hunion

private lemma dense_regular_pair
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v)) :
    Dense {v : S2 |
      (∀ p : S2, N_B p = (v : E3) → Function.Injective (B p)) ∧
      (∀ p : S2, N_B p = -(v : E3) → Function.Injective (B p))} := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  have hN_sphere : ∀ p : S2, N_B p ∈ Metric.sphere (0 : E3) 1 := fun p => by
    rw [Metric.mem_sphere, dist_zero_right]; exact hN_unit p
  have hnegN_sphere : ∀ p : S2, -N_B p ∈ Metric.sphere (0 : E3) 1 := fun p => by
    rw [Metric.mem_sphere, dist_zero_right, norm_neg]; exact hN_unit p
  let Φ₁ : S2 → S2 := Set.codRestrict N_B (Metric.sphere (0 : E3) 1) hN_sphere
  let Φ₂ : S2 → S2 := Set.codRestrict (fun p => -N_B p) (Metric.sphere (0 : E3) 1) hnegN_sphere
  have hΦ₁_c1 : ContMDiff (𝓡 2) (𝓡 2) 1 Φ₁ := hN_c1.codRestrict_sphere hN_sphere
  have hnegN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (fun p => -N_B p) := by
    intro p
    have hneg : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 (fun z : E3 => -z) (N_B p) :=
      contMDiffAt_iff_contDiffAt.mpr contDiffAt_id.neg
    exact hneg.comp p (hN_c1 p)
  have hΦ₂_c1 : ContMDiff (𝓡 2) (𝓡 2) 1 Φ₂ := hnegN_c1.codRestrict_sphere hnegN_sphere
  have hF_inj : ∀ p : S2, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p) := by
    intro p u₁ u₂ h
    have h0 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (u₁ - u₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    have hn : inner ℝ (u₁ - u₂) (u₁ - u₂) = 0 := by
      rw [← hF_iso p, h0, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)
  have hinj₁ : ∀ p : S2,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ₁ p) → Function.Injective (B p) := by
    intro p hinj u₁ u₂ hu
    apply hinj
    have hcoe_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₁ p) :=
      (contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞)) (Φ₁ p)).mdifferentiableAt (by simp)
    have hΦ_diff : MDifferentiableAt (𝓡 2) (𝓡 2) Φ₁ p := (hΦ₁_c1 p).mdifferentiableAt (by simp)
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p =
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₁ p)).comp
          (mfderiv (𝓡 2) (𝓡 2) Φ₁ p) :=
      mfderiv_comp p hcoe_diff hΦ_diff
    apply mfderiv_coe_sphere_injective (Φ₁ p)
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p u₁ =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₁ p) (mfderiv (𝓡 2) (𝓡 2) Φ₁ p u₁) :=
      congr_arg (fun T => T u₁) hcomp
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p u₂ =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₁ p) (mfderiv (𝓡 2) (𝓡 2) Φ₁ p u₂) :=
      congr_arg (fun T => T u₂) hcomp
    rw [← h1, ← h2, hWeing p u₁, hWeing p u₂, hu]
  have hinj₂ : ∀ p : S2,
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ₂ p) → Function.Injective (B p) := by
    intro p hinj u₁ u₂ hu
    apply hinj
    have hcoe_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₂ p) :=
      (contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞)) (Φ₂ p)).mdifferentiableAt (by simp)
    have hΦ_diff : MDifferentiableAt (𝓡 2) (𝓡 2) Φ₂ p := (hΦ₂_c1 p).mdifferentiableAt (by simp)
    have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => -N_B q) p =
        (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₂ p)).comp
          (mfderiv (𝓡 2) (𝓡 2) Φ₂ p) :=
      mfderiv_comp p hcoe_diff hΦ_diff
    have hneg_mf : ∀ u, mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => -N_B q) p u =
        -mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p u := by
      intro u
      have hneg_d : HasMFDerivAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) (fun z : E3 => -z) (N_B p)
          (-ContinuousLinearMap.id ℝ E3) :=
        (hasFDerivAt_id (N_B p)).neg.hasMFDerivAt
      have hN_d : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) N_B p (mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p) :=
        ((hN_c1 p).mdifferentiableAt (by simp)).hasMFDerivAt
      have hc := (hneg_d.comp p hN_d).mfderiv
      exact congr_arg (fun T => T u) hc
    apply mfderiv_coe_sphere_injective (Φ₂ p)
    have h1 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => -N_B q) p u₁ =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₂ p) (mfderiv (𝓡 2) (𝓡 2) Φ₂ p u₁) :=
      congr_arg (fun T => T u₁) hcomp
    have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => -N_B q) p u₂ =
        mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ₂ p) (mfderiv (𝓡 2) (𝓡 2) Φ₂ p u₂) :=
      congr_arg (fun T => T u₂) hcomp
    rw [← h1, ← h2, hneg_mf u₁, hneg_mf u₂, hWeing p u₁, hWeing p u₂, hu]
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨v₀, hv₀⟩ := hUne
  let e₂ := extChartAt (𝓡 2) v₀
  have hv₀_src : v₀ ∈ e₂.source := mem_extChartAt_source v₀
  let W : Set E2 := e₂ '' (U ∩ e₂.source)
  have hW_open : IsOpen W := by
    have heq : W = e₂.target ∩ e₂.symm ⁻¹' (U ∩ e₂.source) := by
      ext y
      constructor
      · rintro ⟨x, ⟨hxU, hxsrc⟩, rfl⟩
        refine ⟨e₂.map_source hxsrc, ?_⟩
        simp [e₂.left_inv hxsrc, hxU, hxsrc]
      · rintro ⟨hytgt, hy⟩
        exact ⟨e₂.symm y, hy, e₂.right_inv hytgt⟩
    rw [heq]
    exact (continuousOn_extChartAt_symm v₀).isOpen_inter_preimage (isOpen_extChartAt_target v₀)
      (hU.inter (isOpen_extChartAt_source v₀))
  have hW_ne : W.Nonempty := ⟨e₂ v₀, v₀, ⟨hv₀, hv₀_src⟩, rfl⟩
  have hW_pos : volume W ≠ 0 := hW_open.measure_ne_zero volume hW_ne
  let S₁ : Set S2 := {p : S2 | ¬ Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ₁ p)}
  let S₂ : Set S2 := {p : S2 | ¬ Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ₂ p)}
  have hZ₁ : volume (e₂ '' (Φ₁ '' S₁ ∩ e₂.source)) = 0 := volume_image_crit_eq_zero hΦ₁_c1 v₀
  have hZ₂ : volume (e₂ '' (Φ₂ '' S₂ ∩ e₂.source)) = 0 := volume_image_crit_eq_zero hΦ₂_c1 v₀
  let Z : Set E2 := (e₂ '' (Φ₁ '' S₁ ∩ e₂.source)) ∪ (e₂ '' (Φ₂ '' S₂ ∩ e₂.source))
  have hZ0 : volume Z = 0 := measure_union_null hZ₁ hZ₂
  have hdiff_ne : (W \ Z).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
    exact hW_pos (measure_mono_null hempty hZ0)
  obtain ⟨y, hyW, hyZ⟩ := hdiff_ne
  obtain ⟨v, ⟨hvU, hv_src⟩, rfl⟩ := hyW
  refine ⟨v, hvU, ?_, ?_⟩
  · intro p hp
    apply hinj₁ p
    by_contra hnot
    apply hyZ
    left
    refine ⟨v, ⟨⟨p, hnot, ?_⟩, hv_src⟩, rfl⟩
    exact Subtype.ext hp
  · intro p hp
    apply hinj₂ p
    by_contra hnot
    apply hyZ
    right
    refine ⟨v, ⟨⟨p, hnot, ?_⟩, hv_src⟩, rfl⟩
    apply Subtype.ext
    change -N_B p = (v : E3)
    rw [hp, neg_neg]

/-! ### Module 2: Positivity, isolated critical points, and strict local extrema -/

private lemma pos_of_selfAdjoint_posSemidef_inj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E →L[ℝ] E)
    (hsa : ∀ u v, inner ℝ (L u) v = inner ℝ u (L v))
    (hpsd : ∀ v, 0 ≤ inner ℝ (L v) v)
    (hinj : Function.Injective L)
    {u : E} (hu : u ≠ 0) :
    0 < inner ℝ (L u) u := by
  rcases (hpsd u).lt_or_eq with hpos | heq
  · exact hpos
  · exfalso
    have h0 : inner ℝ (L u) u = 0 := heq.symm
    have horth : ∀ w : E, inner ℝ (L u) w = 0 := by
      intro w
      by_contra hne
      let a : ℝ := inner ℝ (L u) w
      let b : ℝ := inner ℝ (L w) w
      have hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := by
        intro t
        have h := hpsd (u + t • w)
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          real_inner_comm u (L w), ← hsa u w, h0] at h
        simp only [conj_trivial] at h
        linarith
      -- Pick t with opposite sign to a and small magnitude
      let t : ℝ := -a / (|b| + 1)
      have hden : 0 < |b| + 1 := by positivity
      have hq := hquad t
      have h1 : 2 * t * a + t ^ 2 * b =
          -(a ^ 2 / (|b| + 1) ^ 2) * (2 * (|b| + 1) - b) := by
        dsimp only [t]; field_simp [hden.ne']; ring
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hne
      have hpos2 : 0 < 2 * (|b| + 1) - b := by
        have := le_abs_self b; linarith
      have hneg : -(a ^ 2 / (|b| + 1) ^ 2) * (2 * (|b| + 1) - b) < 0 := by
        have : 0 < (a ^ 2 / (|b| + 1) ^ 2) * (2 * (|b| + 1) - b) := by positivity
        linarith
      linarith
    have hLu0 : L u = 0 := inner_self_eq_zero.mp (horth (L u))
    exact hu (hinj (hLu0.trans (map_zero L).symm))

private lemma exists_local_inj_of_inj_mfderiv_coe
    {Φ : S2 → S2} (hΦ : ContMDiff (𝓡 2) (𝓡 2) 1 Φ) (p : S2)
    (hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => (Φ q : E3)) p)) :
    ∃ U : Set S2, IsOpen U ∧ p ∈ U ∧ Set.InjOn Φ U := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  have hΦ_diff : MDifferentiableAt (𝓡 2) (𝓡 2) Φ p := (hΦ p).mdifferentiableAt (by simp)
  have hcoe_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ p) :=
    (contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞)) (Φ p)).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => (Φ q : E3)) p =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ p)).comp (mfderiv (𝓡 2) (𝓡 2) Φ p) :=
    mfderiv_comp p hcoe_diff hΦ_diff
  have hmf_inj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ p) := by
    intro u₁ u₂ h
    apply hinj; rw [hcomp]; simp [h]
  let L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) Φ p
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hmf_inj, LinearMap.injective_iff_surjective.mp hmf_inj⟩
  let eL : E2 ≃L[ℝ] E2 := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  let c₁ := chartAt E2 p
  let c₂ := chartAt E2 (Φ p)
  let ψ : E2 → E2 := writtenInExtChartAt (𝓡 2) (𝓡 2) p Φ
  let y₀ : E2 := extChartAt (𝓡 2) p p
  have hψ_c1 : ContDiffAt ℝ 1 ψ y₀ := by
    have h := (contMDiffAt_iff.mp (hΦ p)).2
    exact h.contDiffAt (by simp [modelWithCornersSelf_coe])
  have hψ_fderiv : HasFDerivAt ψ (eL : E2 →L[ℝ] E2) y₀ := by
    have heL_coe : (eL : E2 →L[ℝ] E2) = L := by ext x; rfl
    rw [heL_coe]
    have h1 : fderiv ℝ ψ y₀ = L := by
      dsimp only [L]
      rw [hΦ_diff.mfderiv]
      simp [ψ, y₀, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rw [← h1]
    exact (hψ_c1.differentiableAt (by simp)).hasFDerivAt
  let h := hψ_c1.toOpenPartialHomeomorph ψ hψ_fderiv (by simp)
  have hy₀_h : y₀ ∈ h.source := hψ_c1.mem_toOpenPartialHomeomorph_source hψ_fderiv (by simp)
  have h_coe : (h : E2 → E2) = ψ := hψ_c1.toOpenPartialHomeomorph_coe hψ_fderiv (by simp)
  let U : Set S2 := c₁.source ∩ Φ ⁻¹' c₂.source ∩ c₁ ⁻¹' h.source
  have hU_open : IsOpen U := by
    have h1 : IsOpen (c₁.source ∩ Φ ⁻¹' c₂.source) :=
      c₁.open_source.inter (c₂.open_source.preimage hΦ.continuous)
    have h2 : IsOpen (c₁.source ∩ c₁ ⁻¹' h.source) :=
      c₁.continuousOn.isOpen_inter_preimage c₁.open_source h.open_source
    have heq : U = (c₁.source ∩ Φ ⁻¹' c₂.source) ∩ (c₁.source ∩ c₁ ⁻¹' h.source) := by
      ext q; simp [U]; tauto
    rw [heq]
    exact h1.inter h2
  have hp_U : p ∈ U := ⟨⟨mem_chart_source E2 p, mem_chart_source E2 (Φ p)⟩, hy₀_h⟩
  refine ⟨U, hU_open, hp_U, ?_⟩
  intro q₁ hq₁ q₂ hq₂ hΦeq
  have hψeq : h (c₁ q₁) = h (c₁ q₂) := by
    rw [h_coe]
    change c₂ (Φ (c₁.symm (c₁ q₁))) = c₂ (Φ (c₁.symm (c₁ q₂)))
    rw [c₁.left_inv hq₁.1.1, c₁.left_inv hq₂.1.1, hΦeq]
  have hc1eq : c₁ q₁ = c₁ q₂ := h.injOn hq₁.2 hq₂.2 hψeq
  exact c₁.injOn hq₁.1.1 hq₂.1.1 hc1eq

private lemma finite_crit_N
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (v : S2)
    (hreg_pos : ∀ p : S2, N_B p = (v : E3) → Function.Injective (B p))
    (hreg_neg : ∀ p : S2, N_B p = -(v : E3) → Function.Injective (B p)) :
    ({p : S2 | N_B p = (v : E3) ∨ N_B p = -(v : E3)}).Finite := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  let Crit : Set S2 := {p : S2 | N_B p = (v : E3) ∨ N_B p = -(v : E3)}
  have hCrit_closed : IsClosed Crit :=
    (isClosed_eq hN_c1.continuous continuous_const).union
      (isClosed_eq hN_c1.continuous continuous_const)
  have hCrit_comp : IsCompact Crit := hCrit_closed.isCompact
  have hN_sphere : ∀ p : S2, N_B p ∈ Metric.sphere (0 : E3) 1 := fun p => by
    rw [Metric.mem_sphere, dist_zero_right]; exact hN_unit p
  let Φ : S2 → S2 := Set.codRestrict N_B (Metric.sphere (0 : E3) 1) hN_sphere
  have hΦ_c1 : ContMDiff (𝓡 2) (𝓡 2) 1 Φ := hN_c1.codRestrict_sphere hN_sphere
  have hF_inj : ∀ p : S2, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p) := by
    intro p u₁ u₂ h
    have h0 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (u₁ - u₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    have hn : inner ℝ (u₁ - u₂) (u₁ - u₂) = 0 := by
      rw [← hF_iso p, h0, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)
  have hisol : ∀ p ∈ Crit, ∃ U : Set S2, IsOpen U ∧ p ∈ U ∧ U ∩ Crit = {p} := by
    intro p hp
    have hB_inj : Function.Injective (B p) := by
      rcases hp with h1 | h2
      · exact hreg_pos p h1
      · exact hreg_neg p h2
    have hN_inj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => (Φ q : E3)) p) := by
      intro u₁ u₂ hu
      apply hB_inj
      apply hF_inj p
      rw [← hWeing p u₁, ← hWeing p u₂]
      exact hu
    obtain ⟨U₁, hU₁_open, hp_U₁, hU₁_inj⟩ := exists_local_inj_of_inj_mfderiv_coe hΦ_c1 p hN_inj
    let U : Set S2 := U₁ ∩ N_B ⁻¹' {-(N_B p)}ᶜ
    have hU_open : IsOpen U := hU₁_open.inter (isOpen_compl_singleton.preimage hN_c1.continuous)
    have hv_ne_neg : (v : E3) ≠ -(v : E3) := by
      intro heq
      have h2 : (v : E3) = 0 := by
        have : (2 : ℝ) • (v : E3) = 0 := by
          rw [two_smul]
          have := congr_arg (fun z => z + (v : E3)) heq
          simpa using this
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      exact ne_zero_of_mem_unit_sphere v h2
    have hp_U : p ∈ U := by
      refine ⟨hp_U₁, ?_⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
      rcases hp with h1 | h2
      · rw [h1]; exact hv_ne_neg
      · rw [h2, neg_neg]; exact hv_ne_neg.symm
    refine ⟨U, hU_open, hp_U, ?_⟩
    ext q
    constructor
    · rintro ⟨⟨hq1, hq2⟩, hqC⟩
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff] at hq2
      have hNq : N_B q = N_B p := by
        rcases hp with h1 | h2 <;> rcases hqC with h3 | h4
        · rw [h3, h1]
        · exfalso; exact hq2 (by rw [h4, h1])
        · exfalso; exact hq2 (by rw [h3, h2, neg_neg])
        · rw [h4, h2]
      have hΦeq : Φ q = Φ p := Subtype.ext hNq
      exact hU₁_inj hq1 hp_U₁ hΦeq
    · rintro rfl
      exact ⟨hp_U, hp⟩
  choose U hU_open hp_U hU_inter using hisol
  -- Cover compact Crit by open sets U p
  have hcov : Crit ⊆ ⋃ p : Crit, U p.1 p.2 := fun p hp =>
    Set.mem_iUnion.mpr ⟨⟨p, hp⟩, hp_U p hp⟩
  obtain ⟨t, ht⟩ := hCrit_comp.elim_finite_subcover (fun p : Crit => U p.1 p.2)
    (fun p => hU_open p.1 p.2) hcov
  have hsub : Crit ⊆ (Subtype.val '' (t : Set Crit)) := by
    intro q hq
    have hmem := ht hq
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hpt, hqU⟩ := hmem
    have hqp : q ∈ U p.1 p.2 ∩ Crit := ⟨hqU, hq⟩
    rw [hU_inter p.1 p.2] at hqp
    exact ⟨p, hpt, hqp.symm⟩
  exact (t.finite_toSet.image Subtype.val).subset hsub

/-- Second derivative test for `h_v(q) = ⟪F_B q, v⟫` at a regular critical point `p` with
`N_B p = σ • v` (`σ = 1` gives strict local max; `σ = -1` gives strict local min). -/
private lemma strict_local_extremum_at_crit
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hB_sa : IsSelfAdjointEndom B)
    (hB_psd : IsPosSemidefEndom B)
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F_B)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (v : E3) (p : S2) (hNp : N_B p = v) (hB_inj : Function.Injective (B p)) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : S2, dist q p ≤ r → q ≠ p →
      inner ℝ (F_B q) v < inner ℝ (F_B p) v := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  have hF_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 F_B := hF_c3.of_le (by norm_num)
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  let e := extChartAt (𝓡 2) p
  let y₀ : E2 := e p
  have he_tgt : e.target = Set.univ := extChartAt_target_S2 p
  have hy₀ : y₀ ∈ e.target := by rw [he_tgt]; trivial
  have hsymm_y₀ : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
  let Fhat : E2 → E3 := F_B ∘ e.symm
  let Nhat : E2 → E3 := N_B ∘ e.symm
  let H : E2 → ℝ := fun y => inner ℝ (Fhat y) v
  have hFhat_c2 : ContDiff ℝ 2 Fhat :=
    contDiff_iff_contDiffAt.mpr fun y =>
      contDiffAt_comp_extChartAt_symm_E3 hF_c2 p (by rw [he_tgt]; trivial)
  have hNhat_c1 : ContDiff ℝ 1 Nhat :=
    contDiff_iff_contDiffAt.mpr fun y =>
      contDiffAt_comp_extChartAt_symm_E3 hN_c1 p (by rw [he_tgt]; trivial)
  have hH_c2 : ContDiff ℝ 2 H := hFhat_c2.inner ℝ contDiff_const
  -- First derivative of H at any y is inner ℝ v (fderiv Fhat y ·)
  have hH_fderiv_eval : ∀ (y u : E2), fderiv ℝ H y u = inner ℝ v (fderiv ℝ Fhat y u) := by
    intro y u
    have hFd : HasFDerivAt Fhat (fderiv ℝ Fhat y) y :=
      (hFhat_c2.differentiable (by norm_num) y).hasFDerivAt
    have hHd : HasFDerivAt H
        (fderiv ℝ (fun z => inner ℝ (Fhat z) v) y) y :=
      (hH_c2.differentiable (by norm_num) y).hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => y + t • u) u 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y
      rwa [one_smul] at h
    have h1 : HasDerivAt (fun t : ℝ => H (y + t • u)) (fderiv ℝ H y u) 0 := by
      have h' : HasFDerivAt H (fderiv ℝ H y) (y + (0 : ℝ) • u) := by
        simpa using (hH_c2.differentiable (by norm_num) y).hasFDerivAt
      exact h'.comp_hasDerivAt (0 : ℝ) hline
    have hFline : HasDerivAt (fun t : ℝ => Fhat (y + t • u)) (fderiv ℝ Fhat y u) 0 := by
      have h' : HasFDerivAt Fhat (fderiv ℝ Fhat y) (y + (0 : ℝ) • u) := by
        simpa using hFd
      exact h'.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ => H (y + t • u)) (inner ℝ (fderiv ℝ Fhat y u) v) 0 := by
      have hi := hFline.inner ℝ (hasDerivAt_const (0 : ℝ) v)
      simpa only [H, inner_zero_right, zero_add] using hi
    rw [real_inner_comm]
    exact h1.unique h2
  -- First derivative of H at y₀ is 0
  have hH_d0 : fderiv ℝ H y₀ = 0 := by
    ext u
    rw [hH_fderiv_eval y₀ u, zero_apply]
    have hev : fderiv ℝ Fhat y₀ u = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u :=
      fderiv_comp_extChartAt_symm_self_E3 hF_c1 p u
    rw [hev, ← hNp]
    exact (hN_unit p).2 u
  -- Compute second directional derivative fderiv ℝ (fderiv ℝ H) y₀ u u = -inner ℝ (B p u) u
  have hH_dd : ∀ u : E2, fderiv ℝ (fderiv ℝ H) y₀ u u = -inner ℝ (B p u) u := by
    intro u
    let γ : ℝ → E2 := fun t => y₀ + t • u
    let f : ℝ → E3 := fun t => Fhat (γ t)
    let n : ℝ → E3 := fun t => Nhat (γ t)
    have hγ_d : ∀ t : ℝ, HasDerivAt γ u t := fun t => by
      have h := ((hasDerivAt_id t).smul_const u).const_add y₀
      rwa [one_smul] at h
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hf_d : ∀ t : ℝ, HasDerivAt f (fderiv ℝ Fhat (γ t) u) t := fun t =>
      (hFhat_c2.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hn_d : ∀ t : ℝ, HasDerivAt n (fderiv ℝ Nhat (γ t) u) t := fun t =>
      (hNhat_c1.differentiable (by norm_num) (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_d t)
    have hFhat_fderiv_c1 : ContDiff ℝ 1 (fderiv ℝ Fhat) :=
      hFhat_c2.fderiv_right (m := 1) (by norm_num)
    have hFhat_u_d : HasDerivAt (fun t => fderiv ℝ Fhat (γ t) u)
        (fderiv ℝ (fderiv ℝ Fhat) y₀ u u) 0 := by
      have h1 : HasFDerivAt (fun y => fderiv ℝ Fhat y u)
          ((ContinuousLinearMap.apply ℝ E3 u).comp (fderiv ℝ (fderiv ℝ Fhat) y₀)) (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.apply ℝ E3 u).hasFDerivAt.comp y₀
          (hFhat_fderiv_c1.differentiable (by norm_num) y₀).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) (hγ_d 0)
    -- Orthogonality inner (n t) (fderiv Fhat (γ t) u) = 0 for all t
    have horth : ∀ t : ℝ, inner ℝ (n t) (fderiv ℝ Fhat (γ t) u) = 0 := by
      intro t
      let q : S2 := e.symm (γ t)
      have hF_md : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) F_B q :=
        (hF_c1 q).mdifferentiableAt (by simp)
      have he_symm_md : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm (γ t) :=
        ((contMDiffOn_extChartAt_symm (I := 𝓡 2) (n := 1) p (γ t)
          (by rw [he_tgt]; trivial)).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds (by rw [he_tgt]; trivial))).mdifferentiableAt (by simp)
      have hmf : fderiv ℝ Fhat (γ t) u =
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B q (mfderiv (𝓡 2) (𝓡 2) e.symm (γ t) u) := by
        have h1 : fderiv ℝ Fhat (γ t) = mfderiv (𝓡 2) 𝓘(ℝ, E3) Fhat (γ t) :=
          mfderiv_eq_fderiv.symm
        have h2 : mfderiv (𝓡 2) 𝓘(ℝ, E3) Fhat (γ t) =
            (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B q).comp (mfderiv (𝓡 2) (𝓡 2) e.symm (γ t)) :=
          mfderiv_comp (γ t) hF_md he_symm_md
        rw [h1, h2]
        rfl
      rw [hmf]
      exact (hN_unit q).2 _
    have hprod_d : HasDerivAt (fun t => inner ℝ (n t) (fderiv ℝ Fhat (γ t) u))
        (inner ℝ (n 0) (fderiv ℝ (fderiv ℝ Fhat) y₀ u u) +
          inner ℝ (fderiv ℝ Nhat (γ 0) u) (fderiv ℝ Fhat (γ 0) u)) 0 := by
      have h := (hn_d 0).inner ℝ hFhat_u_d
      simpa [hγ0] using h
    have hprod_d0 : HasDerivAt (fun t => inner ℝ (n t) (fderiv ℝ Fhat (γ t) u)) 0 0 := by
      have heq : (fun t => inner ℝ (n t) (fderiv ℝ Fhat (γ t) u)) = fun _ => 0 :=
        funext horth
      rw [heq]; exact hasDerivAt_const 0 0
    have hsum0 := hprod_d.unique hprod_d0
    -- Relate fderiv (fderiv H) y₀ u u to inner (fderiv (fderiv Fhat) y₀ u u) v
    have hH_fderiv_c1 : ContDiff ℝ 1 (fderiv ℝ H) := hH_c2.fderiv_right (m := 1) (by norm_num)
    have hH_u_d1 : HasDerivAt (fun t => fderiv ℝ H (γ t) u)
        (fderiv ℝ (fderiv ℝ H) y₀ u u) 0 := by
      have h1 : HasFDerivAt (fun y => fderiv ℝ H y u)
          ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ H) y₀)) (γ 0) := by
        rw [hγ0]
        exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp y₀
          (hH_fderiv_c1.differentiable (by norm_num) y₀).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) (hγ_d 0)
    have hH_u_eq : (fun t => fderiv ℝ H (γ t) u) =
        fun t => inner ℝ v (fderiv ℝ Fhat (γ t) u) := by
      funext t
      exact hH_fderiv_eval (γ t) u
    have hH_u_d2 : HasDerivAt (fun t => fderiv ℝ H (γ t) u)
        (inner ℝ v (fderiv ℝ (fderiv ℝ Fhat) y₀ u u)) 0 := by
      rw [hH_u_eq]
      have h := (hasDerivAt_const (0 : ℝ) v).inner ℝ hFhat_u_d
      simpa only [inner_zero_left, add_zero] using h
    have hdd_eq := hH_u_d1.unique hH_u_d2
    have hn0 : n 0 = v := by simp [n, Nhat, γ, hsymm_y₀, hNp]
    let uT : TangentSpace (𝓡 2) p := u
    let wF : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p uT
    let wFB : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p uT)
    have hF0 : fderiv ℝ Fhat (γ 0) u = wF := by
      rw [hγ0]; exact fderiv_comp_extChartAt_symm_self_E3 hF_c1 p uT
    have hN0 : fderiv ℝ Nhat (γ 0) u = wFB := by
      rw [hγ0, fderiv_comp_extChartAt_symm_self_E3 hN_c1 p uT, hWeing p uT]
    have hiso : inner ℝ wFB wF = inner ℝ (B p uT) uT :=
      hF_iso p (B p uT) uT
    rw [hn0, hF0, hN0, hiso] at hsum0
    linarith
  -- Uniform negative upper bound on unit sphere of E2
  let S1 : Set E2 := Metric.sphere (0 : E2) 1
  have hS1_comp : IsCompact S1 := isCompact_sphere (0 : E2) 1
  have hS1_ne : S1.Nonempty := by
    refine ⟨basisVec2 0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    simp [basisVec2]
  have hQ_cont : Continuous (fun u : E2 => fderiv ℝ (fderiv ℝ H) y₀ u u) := by
    have h1 : Continuous (fun u : E2 => fderiv ℝ (fderiv ℝ H) y₀ u) :=
      (fderiv ℝ (fderiv ℝ H) y₀).continuous
    exact isBoundedBilinearMap_apply.continuous.comp (h1.prodMk continuous_id)
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ := hS1_comp.exists_isMaxOn hS1_ne hQ_cont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hu₀_mem
    norm_num at hu₀_mem
  have hBu₀_pos : 0 < inner ℝ (B p u₀) u₀ :=
    pos_of_selfAdjoint_posSemidef_inj (B p) (hB_sa p) (hB_psd p) hB_inj hu₀_ne
  let c : ℝ := inner ℝ (B p u₀) u₀
  have hc_pos : 0 < c := hBu₀_pos
  have hQ_le : ∀ w : E2, fderiv ℝ (fderiv ℝ H) y₀ w w ≤ -c * ‖w‖ ^ 2 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · let u : E2 := ‖w‖⁻¹ • w
      have hu_mem : u ∈ S1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        dsimp only [u]
        rw [norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
      have hle : fderiv ℝ (fderiv ℝ H) y₀ u u ≤ -c := by
        have h1 : fderiv ℝ (fderiv ℝ H) y₀ u u ≤ fderiv ℝ (fderiv ℝ H) y₀ u₀ u₀ :=
          hu₀_max hu_mem
        rwa [hH_dd u₀] at h1
      have hscale : fderiv ℝ (fderiv ℝ H) y₀ w w =
          ‖w‖ ^ 2 * fderiv ℝ (fderiv ℝ H) y₀ u u := by
        have hw_eq : w = ‖w‖ • u := by
          dsimp only [u]
          rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
        conv_lhs => rw [hw_eq]
        simp only [map_smul, smul_apply, smul_eq_mul]
        ring
      rw [hscale]
      nlinarith [sq_nonneg ‖w‖]
  -- Continuity of second derivative at y₀ gives ball where Hessian is strictly negative
  have hc1_H : ContDiffAt ℝ 1 (fderiv ℝ H) y₀ :=
    hH_c2.contDiffAt.fderiv_right (m := 1) (by norm_num)
  obtain ⟨ρ, hρ_pos, hρ⟩ :=
    Metric.continuousAt_iff.mp (hc1_H.continuousAt_fderiv (by norm_num)) (c / 2) (by linarith)
  have hH_strict : ∀ y : E2, dist y y₀ < ρ → y ≠ y₀ → H y < H y₀ := by
    intro y hy_dist hy_ne
    let w : E2 := y - y₀
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hy_ne
    have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let φ : ℝ → ℝ := fun t => H (y₀ + t • w)
    let φ' : ℝ → ℝ := fun t => fderiv ℝ H (y₀ + t • w) w
    have hγ_d : ∀ t : ℝ, HasDerivAt (fun s => y₀ + s • w) w t := fun t => by
      have h := ((hasDerivAt_id t).smul_const w).const_add y₀
      rwa [one_smul] at h
    have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t => by
      have hHd : HasFDerivAt H (fderiv ℝ H (y₀ + t • w)) (y₀ + t • w) :=
        (hH_c2.differentiable (by norm_num) (y₀ + t • w)).hasFDerivAt
      exact hHd.comp_hasDerivAt t (hγ_d t)
    have hφ'_d : ∀ t : ℝ, HasDerivAt φ' (fderiv ℝ (fderiv ℝ H) (y₀ + t • w) w w) t := fun t => by
      have h1 : HasFDerivAt (fun z => fderiv ℝ H z w)
          ((ContinuousLinearMap.apply ℝ ℝ w).comp (fderiv ℝ (fderiv ℝ H) (y₀ + t • w)))
          (y₀ + t • w) :=
        (ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp (y₀ + t • w)
          ((hH_c2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
            (y₀ + t • w)).hasFDerivAt
      exact h1.comp_hasDerivAt t (hγ_d t)
    have hφ''_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        fderiv ℝ (fderiv ℝ H) (y₀ + t • w) w w < 0 := by
      intro t ht
      have hdist_t : dist (y₀ + t • w) y₀ < ρ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        have htw : t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg w)
        rw [one_mul] at htw
        have hwn : ‖w‖ < ρ := by simpa [w, dist_eq_norm] using hy_dist
        linarith
      have hdiff_norm : ‖fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀‖ < c / 2 := by
        simpa [dist_eq_norm] using hρ hdist_t
      have hbound : |(fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀) w w| ≤
          ‖fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀‖ * ‖w‖ * ‖w‖ := by
        have h1 := ContinuousLinearMap.le_opNorm
          ((fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀) w) w
        have h2 := ContinuousLinearMap.le_opNorm
          (fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀) w
        have h3 : ‖((fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀) w) w‖ ≤
            ‖fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀‖ * ‖w‖ * ‖w‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg w))
        simpa [Real.norm_eq_abs] using h3
      have hsub_val : (fderiv ℝ (fderiv ℝ H) (y₀ + t • w) - fderiv ℝ (fderiv ℝ H) y₀) w w =
          fderiv ℝ (fderiv ℝ H) (y₀ + t • w) w w - fderiv ℝ (fderiv ℝ H) y₀ w w := by
        simp
      rw [hsub_val] at hbound
      have hle_abs := le_abs_self
        (fderiv ℝ (fderiv ℝ H) (y₀ + t • w) w w - fderiv ℝ (fderiv ℝ H) y₀ w w)
      have hQw := hQ_le w
      have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos hw_norm_pos
      nlinarith
    have hφ'_anti : StrictAntiOn φ' (Set.Icc 0 1) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
        (fun t _ => (hφ'_d t).continuousAt.continuousWithinAt)
        (fun t ht => (hφ'_d t).hasDerivWithinAt)
        (fun t ht => hφ''_neg t (interior_subset ht))
    have hφ'_neg : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), φ' t < 0 := by
      intro t ht
      rw [interior_Icc] at ht
      have hlt := hφ'_anti (Set.left_mem_Icc.mpr zero_le_one) ⟨ht.1.le, ht.2.le⟩ ht.1
      have h0 : φ' 0 = 0 := by simp [φ', hH_d0]
      linarith
    have hφ_anti : StrictAntiOn φ (Set.Icc 0 1) :=
      strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
        (fun t _ => (hφ_d t).continuousAt.continuousWithinAt)
        (fun t ht => (hφ_d t).hasDerivWithinAt)
        hφ'_neg
    have hlt := hφ_anti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_lt_one
    simpa [φ, w] using hlt
  -- Pull back neighborhood from E2 to S2 using continuity of e at p
  have he_cont : ContinuousAt e p :=
    ((chartAt E2 p).continuousOn p (mem_chart_source E2 p)).continuousAt
      ((chartAt E2 p).open_source.mem_nhds (mem_chart_source E2 p))
  have hmem_nhds : e.source ∩ e ⁻¹' Metric.ball y₀ ρ ∈ 𝓝 p := by
    refine Filter.inter_mem ((isOpen_extChartAt_source p).mem_nhds (mem_extChartAt_source p)) ?_
    exact he_cont (Metric.ball_mem_nhds y₀ hρ_pos)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  refine ⟨r₁ / 2, by linarith, fun q hq hne => ?_⟩
  have hq_ball : q ∈ Metric.ball p r₁ := by
    rw [Metric.mem_ball]; linarith
  have hq_mem := hr₁ hq_ball
  have hq_src : q ∈ e.source := hq_mem.1
  have hq_dist : dist (e q) y₀ < ρ := hq_mem.2
  have hq_ne : e q ≠ y₀ := by
    intro heq
    apply hne
    have := congr_arg e.symm heq
    rwa [e.left_inv hq_src, hsymm_y₀] at this
  have hlt := hH_strict (e q) hq_dist hq_ne
  simpa [H, Fhat, e.left_inv hq_src, hsymm_y₀] using hlt

/-! ### Module 3 & 4: Radial Extension, Discrete Gradient Ascent, and Unique Maximum -/

private lemma exists_ne_in_ball_S2 (q : S2) {r : ℝ} (hr : 0 < r) :
    ∃ y : S2, dist y q < r ∧ y ≠ q := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  let e : OpenPartialHomeomorph S2 E2 := chartAt E2 q
  have he_tgt : e.target = Set.univ := stereographic'_target (-q)
  have hcont_t : ContinuousAt (fun t : ℝ => e.symm (e q + t • basisVec2 0)) 0 := by
    let φ : ℝ → E2 := fun t => e q + t • basisVec2 0
    have h1 : ContinuousAt e.symm (φ 0) :=
      (e.continuousOn_symm (φ 0) (by rw [he_tgt]; trivial)).continuousAt
        (e.open_target.mem_nhds (by rw [he_tgt]; trivial))
    have h2 : ContinuousAt φ 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    exact h1.comp h2
  have hmem : (fun t : ℝ => e.symm (e q + t • basisVec2 0)) ⁻¹' Metric.ball q r ∈
      𝓝 (0 : ℝ) := by
    have h0 : e.symm (e q + (0 : ℝ) • basisVec2 0) = q := by
      simp [e.left_inv (mem_chart_source E2 q)]
    apply hcont_t
    change Metric.ball q r ∈ 𝓝 (e.symm (e q + (0 : ℝ) • basisVec2 0))
    rw [h0]
    exact Metric.ball_mem_nhds q hr
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hmem
  let y : S2 := e.symm (e q + (ε / 2) • basisVec2 0)
  have hy_ball : y ∈ Metric.ball q r :=
    hε (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hy_ne : y ≠ q := by
    intro heq
    have h1 := congr_arg e heq
    rw [e.right_inv (by rw [he_tgt]; trivial)] at h1
    have h2 : (ε / 2) • basisVec2 0 = 0 := by
      have := congr_arg (fun z => z - e q) h1
      simpa using this
    have h3 : basisVec2 0 = 0 := (smul_eq_zero.mp h2).resolve_left (by linarith)
    have h4 := congr_arg (fun z : E2 => z 0) h3
    simp [basisVec2] at h4
  exact ⟨y, Metric.mem_ball.mp hy_ball, hy_ne⟩

private lemma radial_grad_crit_iff
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F_B N_B : S2 → E3}
    (hF_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 F_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (v : S2) :
    let h : S2 → ℝ := fun q => inner ℝ (F_B q) (v : E3)
    let V : E3 → E3 := gradient (radialExtend h)
    Continuous (fun x : S2 => V (x : E3)) ∧
    (∀ x : S2, inner ℝ (x : E3) (V (x : E3)) = 0) ∧
    (∀ x : S2, V (x : E3) = 0 ↔ N_B x = (v : E3) ∨ N_B x = -(v : E3)) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := fact_finrank_E3
  intro h V
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B := hF_c2.of_le (by norm_num)
  have hF_inj : ∀ p : S2, Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p) := by
    intro p u₁ u₂ h0eq
    have h0 : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (u₁ - u₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h0eq
    have hn : inner ℝ (u₁ - u₂) (u₁ - u₂) = 0 := by
      rw [← hF_iso p, h0, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)
  have hh_md2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 h := by
    have hlin : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 2 (fun z : E3 => inner ℝ z (v : E3)) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.inner ℝ contDiff_const)
    exact hlin.comp hF_c2
  have hhExt_c2 : ∀ y : E3, y ≠ 0 → ContDiffAt ℝ 2 (radialExtend h) y :=
    fun y hy => contDiffAt_radialExtend hh_md2 hy
  have hV_inner : ∀ (y : E3), y ≠ 0 → ∀ w : E3, inner ℝ (V y) w = fderiv ℝ (radialExtend h) y w := by
    intro y hy w
    have hd : DifferentiableAt ℝ (radialExtend h) y := (hhExt_c2 y hy).differentiableAt (by simp)
    exact hd.hasFDerivAt.hasGradientAt.fderiv_apply.symm
  have hV_cont_nz : ∀ y : E3, y ≠ 0 → ContinuousAt V y := by
    intro y hy
    have hfd_cont : ContinuousAt (fderiv ℝ (radialExtend h)) y :=
      (hhExt_c2 y hy).continuousAt_fderiv (by norm_num)
    have heq : V = (InnerProductSpace.toDual ℝ E3).symm ∘ fderiv ℝ (radialExtend h) := by
      funext z; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E3).symm.continuous.continuousAt.comp hfd_cont
  have hV_cont_S2 : Continuous (fun x : S2 => V (x : E3)) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hV_cont_nz (x : E3) (ne_zero_of_mem_unit_sphere x)).comp continuous_subtype_val.continuousAt
  have hV_orth_rad : ∀ x : S2, inner ℝ (x : E3) (V (x : E3)) = 0 := by
    intro x
    have hx_ne : (x : E3) ≠ 0 := ne_zero_of_mem_unit_sphere x
    have hx_norm : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
    let g : ℝ → ℝ := fun t => radialExtend h ((1 + t) • (x : E3))
    have hg_eq : g =ᶠ[𝓝 (0 : ℝ)] fun _ => h x := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
      have hpos : 0 < 1 + t := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        linarith [(abs_lt.mp ht).1]
      have hnz : (1 + t) • (x : E3) ≠ 0 := smul_ne_zero hpos.ne' hx_ne
      dsimp only [g, radialExtend]
      rw [dif_neg hnz]
      congr 1
      apply Subtype.ext
      change ‖(1 + t) • (x : E3)‖⁻¹ • ((1 + t) • (x : E3)) = (x : E3)
      rw [norm_smul, Real.norm_of_nonneg hpos.le, hx_norm, mul_one, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul]
    have hg_d1 : HasDerivAt g (fderiv ℝ (radialExtend h) (x : E3) (x : E3)) 0 := by
      have hline : HasDerivAt (fun t : ℝ => (1 + t) • (x : E3)) (x : E3) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const (x : E3)
        simpa using h1
      have hd : HasFDerivAt (radialExtend h) (fderiv ℝ (radialExtend h) (x : E3))
          ((1 + (0 : ℝ)) • (x : E3)) := by
        simpa using ((hhExt_c2 (x : E3) hx_ne).differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hline
    have hg_d2 : HasDerivAt g 0 0 := (hasDerivAt_const 0 (h x)).congr_of_eventuallyEq hg_eq
    have h0 := hg_d1.unique hg_d2
    rw [real_inner_comm, hV_inner (x : E3) hx_ne (x : E3)]
    exact h0
  refine ⟨hV_cont_S2, hV_orth_rad, ?_⟩
  intro x
  have hx_ne : (x : E3) ≠ 0 := ne_zero_of_mem_unit_sphere x
  have hx_norm : ‖(x : E3)‖ = 1 := norm_eq_of_mem_sphere x
  have hcoe_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 (Subtype.val : S2 → E3) :=
    contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞))
  have hchain : ∀ u : TangentSpace (𝓡 2) x,
      inner ℝ (V (x : E3)) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x u) =
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B x u) (v : E3) := by
    intro u
    let e := extChartAt (𝓡 2) x
    let y₀ : E2 := e x
    have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source x)
    have hsymm_y₀ : e.symm y₀ = x := e.left_inv (mem_extChartAt_source x)
    let uE : E2 := u
    let wcoe : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x u
    let wF : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B x u
    let γ : ℝ → E2 := fun t => y₀ + t • uE
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hγ_d : HasDerivAt γ uE 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const uE).const_add y₀
      rwa [one_smul] at h1
    have hcoe_d : HasDerivAt (fun t => ((Subtype.val : S2 → E3) ∘ e.symm) (γ t)) wcoe 0 := by
      have hFd := ((contDiffAt_comp_extChartAt_symm_E3 hcoe_c1 x hy₀).differentiableAt
        (by simp)).hasFDerivAt
      have h1 := (by rw [hγ0]; exact hFd : HasFDerivAt _ _ (γ 0)).comp_hasDerivAt 0 hγ_d
      rwa [fderiv_comp_extChartAt_symm_self_E3 hcoe_c1 x u] at h1
    have hF_d : HasDerivAt (fun t => (F_B ∘ e.symm) (γ t)) wF 0 := by
      have hFd := ((contDiffAt_comp_extChartAt_symm_E3 hF_c1 x hy₀).differentiableAt
        (by simp)).hasFDerivAt
      have h1 := (by rw [hγ0]; exact hFd : HasFDerivAt _ _ (γ 0)).comp_hasDerivAt 0 hγ_d
      rwa [fderiv_comp_extChartAt_symm_self_E3 hF_c1 x u] at h1
    have hhExt_d : HasDerivAt (fun t => radialExtend h (((Subtype.val : S2 → E3) ∘ e.symm) (γ t)))
        (fderiv ℝ (radialExtend h) (x : E3) wcoe) 0 := by
      have hd : HasFDerivAt (radialExtend h) (fderiv ℝ (radialExtend h) (x : E3))
          (((Subtype.val : S2 → E3) ∘ e.symm) (γ 0)) := by
        simpa [γ, hsymm_y₀] using ((hhExt_c2 (x : E3) hx_ne).differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hcoe_d
    have hfun_eq : (fun t => radialExtend h (((Subtype.val : S2 → E3) ∘ e.symm) (γ t))) =
        fun t => inner ℝ ((F_B ∘ e.symm) (γ t)) (v : E3) := by
      funext t
      let q : S2 := e.symm (γ t)
      have hq_ne : (q : E3) ≠ 0 := ne_zero_of_mem_unit_sphere q
      have hq_norm : ‖(q : E3)‖ = 1 := norm_eq_of_mem_sphere q
      change radialExtend h (q : E3) = h q
      dsimp only [radialExtend]
      rw [dif_neg hq_ne]
      congr 1
      apply Subtype.ext
      simp [hq_norm]
    have hRHS_d : HasDerivAt (fun t => radialExtend h (((Subtype.val : S2 → E3) ∘ e.symm) (γ t)))
        (inner ℝ wF (v : E3)) 0 := by
      rw [hfun_eq]
      have hi := hF_d.inner ℝ (hasDerivAt_const (0 : ℝ) (v : E3))
      simpa only [inner_zero_right, zero_add] using hi
    change inner ℝ (V (x : E3)) wcoe = inner ℝ wF (v : E3)
    rw [hV_inner (x : E3) hx_ne wcoe]
    exact hhExt_d.unique hRHS_d
  constructor
  · intro hVx0
    have hv_orth : ∀ u : TangentSpace (𝓡 2) x,
        inner ℝ (v : E3) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B x u) = 0 := by
      intro u
      let wcoe : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x u
      let wF : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B x u
      change inner ℝ (v : E3) wF = 0
      rw [real_inner_comm]
      have hc : inner ℝ (V (x : E3)) wcoe = inner ℝ wF (v : E3) := hchain u
      rw [← hc, hVx0, inner_zero_left]
    have hv_eq : (v : E3) = (inner ℝ (v : E3) (N_B x)) • (N_B x) :=
      mem_orth_eq_smul_unit_of_inj (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B x) (hF_inj x)
        (hN_unit x).1 (hN_unit x).2 hv_orth
    have hnorm_eq : |inner ℝ (v : E3) (N_B x)| = 1 := by
      have h1 := congr_arg norm hv_eq
      rw [norm_eq_of_mem_sphere v, norm_smul, (hN_unit x).1, mul_one, Real.norm_eq_abs] at h1
      exact h1.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm_eq with h1 | hneg1
    · left; rw [h1, one_smul] at hv_eq; exact hv_eq.symm
    · right; rw [hneg1, neg_one_smul] at hv_eq
      have := congr_arg Neg.neg hv_eq; simpa using this.symm
  · intro hNx
    have hV_orth_tan : ∀ u : TangentSpace (𝓡 2) x,
        inner ℝ (V (x : E3)) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x u) = 0 := by
      intro u
      let wF : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B x u
      have hc : inner ℝ (V (x : E3)) (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x u) =
          inner ℝ wF (v : E3) := hchain u
      rw [hc, real_inner_comm]
      rcases hNx with h1 | h2
      · rw [← h1]; exact (hN_unit x).2 u
      · have hv_eq : (v : E3) = -N_B x := by
          have := congr_arg Neg.neg h2; simpa using this.symm
        rw [hv_eq, inner_neg_left, (hN_unit x).2 u, neg_zero]
    have hV_eq : V (x : E3) = (inner ℝ (V (x : E3)) (x : E3)) • (x : E3) :=
      mem_orth_eq_smul_unit_of_inj (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) x)
        (mfderiv_coe_sphere_injective x) hx_norm (inner_self_mfderiv_coe_sphere x) hV_orth_tan
    rw [real_inner_comm, hV_orth_rad x, zero_smul] at hV_eq
    exact hV_eq

private lemma exists_ascent_map
    {h : S2 → ℝ} (hh_md2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 h)
    (hV_cont_S2 : Continuous (fun x : S2 => gradient (radialExtend h) (x : E3)))
    (hV_orth_rad : ∀ x : S2, inner ℝ (x : E3) (gradient (radialExtend h) (x : E3)) = 0)
    {r : ℝ} (hr_pos : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ T : S2 → S2,
      Continuous T ∧
      (∀ x : S2, dist (T x) x < r / 2) ∧
      (∀ x : S2, h x + (δ / 2) * ‖gradient (radialExtend h) (x : E3)‖ ^ 2 ≤ h (T x)) := by
  let hExt : E3 → ℝ := radialExtend h
  let V : E3 → E3 := gradient hExt
  have hV_orth : ∀ x : S2, inner ℝ (x : E3) (V (x : E3)) = 0 := hV_orth_rad
  have hhExt_c2 : ∀ y : E3, y ≠ 0 → ContDiffAt ℝ 2 hExt y :=
    fun y hy => contDiffAt_radialExtend hh_md2 hy
  have hV_inner : ∀ (y : E3), y ≠ 0 → ∀ w : E3, inner ℝ (V y) w = fderiv ℝ hExt y w := by
    intro y hy w
    have hd : DifferentiableAt ℝ hExt y := (hhExt_c2 y hy).differentiableAt (by simp)
    exact hd.hasFDerivAt.hasGradientAt.fderiv_apply.symm
  have hBV_ex : ∃ B_V : ℝ, 1 ≤ B_V ∧ ∀ x : S2, ‖V (x : E3)‖ ≤ B_V := by
    obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn isConnected_S2_univ.nonempty
      hV_cont_S2.norm.continuousOn
    exact ⟨max 1 ‖V (x₀ : E3)‖, le_max_left _ _, fun x =>
      (hx₀ (Set.mem_univ x)).trans (le_max_right _ _)⟩
  obtain ⟨B_V, hBV_ge1, hBV_le⟩ := hBV_ex
  let K_ann : Set E3 := Metric.closedBall (0 : E3) 2 \ Metric.ball (0 : E3) 1
  have hKann_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : E3) 2).diff Metric.isOpen_ball
  have hKann_cont : ContinuousOn (fun y : E3 => ‖fderiv ℝ (fderiv ℝ hExt) y‖) K_ann := by
    intro y hy
    have hy_ne : y ≠ 0 := by
      intro h0
      have : y ∉ Metric.ball (0 : E3) 1 := hy.2
      rw [h0] at this
      exact this (Metric.mem_ball_self zero_lt_one)
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ hExt) y :=
      (hhExt_c2 y hy_ne).fderiv_right (by norm_num)
    exact (hc1.continuousAt_fderiv (by norm_num)).norm.continuousWithinAt
  have hM_ex : ∃ M : ℝ, 1 ≤ M ∧ ∀ y ∈ K_ann, ‖fderiv ℝ (fderiv ℝ hExt) y‖ ≤ M := by
    by_cases hne : K_ann.Nonempty
    · obtain ⟨y₀, hy₀, hy₀_max⟩ := hKann_comp.exists_isMaxOn hne hKann_cont
      exact ⟨max 1 ‖fderiv ℝ (fderiv ℝ hExt) y₀‖, le_max_left _ _, fun y hy =>
        (hy₀_max hy).trans (le_max_right _ _)⟩
    · exact ⟨1, le_refl 1, fun y hy => False.elim (hne ⟨y, hy⟩)⟩
  obtain ⟨M, hM_ge1, hM_le⟩ := hM_ex
  let δ : ℝ := min (1 / (2 * M)) (min (1 / B_V) (r / (4 * B_V)))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδM : δ * M ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * M) := min_le_left _ _
    have hM_pos : 0 < M := by linarith
    have := mul_le_mul_of_nonneg_right h1 hM_pos.le
    have h2 : 1 / (2 * M) * M = 1 / 2 := by field_simp [hM_pos.ne']
    linarith
  have hδBV_le1 : δ * B_V ≤ 1 := by
    have h1 : δ ≤ 1 / B_V := (min_le_right _ _).trans (min_le_left _ _)
    have hBV_pos : 0 < B_V := by linarith
    have := mul_le_mul_of_nonneg_right h1 hBV_pos.le
    have h2 : 1 / B_V * B_V = 1 := by field_simp [hBV_pos.ne']
    linarith
  have hδBV_lt : δ * B_V < r / 2 := by
    have h1 : δ ≤ r / (4 * B_V) := (min_le_right _ _).trans (min_le_right _ _)
    have hBV_pos : 0 < B_V := by linarith
    have := mul_le_mul_of_nonneg_right h1 hBV_pos.le
    have h2 : r / (4 * B_V) * B_V = r / 4 := by field_simp [hBV_pos.ne']
    linarith
  have hstep_norm_ge1 : ∀ (x : S2) (t : ℝ), 1 ≤ ‖(x : E3) + t • V (x : E3)‖ := by
    intro x t
    have hsq : ‖(x : E3) + t • V (x : E3)‖ ^ 2 = 1 + t ^ 2 * ‖V (x : E3)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
        real_inner_comm (x : E3) (V (x : E3)), hV_orth x]
      simp only [conj_trivial, mul_zero, add_zero, zero_add]
      ring
    nlinarith [norm_nonneg ((x : E3) + t • V (x : E3)), sq_nonneg t, sq_nonneg ‖V (x : E3)‖]
  have hstep_ne : ∀ x : S2, (x : E3) + δ • V (x : E3) ≠ 0 := fun x =>
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hstep_norm_ge1 x δ))
  let T : S2 → S2 := fun x =>
    ⟨‖(x : E3) + δ • V (x : E3)‖⁻¹ • ((x : E3) + δ • V (x : E3)), by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hstep_ne x))⟩
  have hT_cont : Continuous T := by
    apply Continuous.subtype_mk
    have hV_cont : Continuous (fun x : S2 => V (x : E3)) := hV_cont_S2
    have hsum : Continuous (fun x : S2 => (x : E3) + δ • V (x : E3)) :=
      continuous_subtype_val.add (hV_cont.const_smul δ)
    exact (hsum.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hstep_ne x))).smul hsum
  have hT_dist : ∀ x : S2, dist (T x) x ≤ δ * ‖V (x : E3)‖ := by
    intro x
    let R : ℝ := ‖(x : E3) + δ • V (x : E3)‖
    have hR_ge1 : 1 ≤ R := hstep_norm_ge1 x δ
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
    have hR_sq : R ^ 2 = 1 + δ ^ 2 * ‖V (x : E3)‖ ^ 2 := by
      dsimp only [R]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
        real_inner_comm (x : E3) (V (x : E3)), hV_orth x]
      simp only [conj_trivial, mul_zero, add_zero, zero_add]
      ring
    have hdot : inner ℝ (T x : E3) (x : E3) = R⁻¹ := by
      change inner ℝ (R⁻¹ • ((x : E3) + δ • V (x : E3))) (x : E3) = R⁻¹
      rw [inner_smul_left, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere x, real_inner_comm (x : E3) (V (x : E3)), hV_orth x]
      simp
    have hdist_sq : dist (T x) x ^ 2 = 2 - 2 * R⁻¹ := by
      change dist (T x : E3) (x : E3) ^ 2 = 2 - 2 * R⁻¹
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        norm_eq_of_mem_sphere (T x), norm_eq_of_mem_sphere x,
        real_inner_comm (T x : E3) (x : E3), hdot]
      ring
    have halg : 2 - 2 * R⁻¹ ≤ R ^ 2 - 1 := by
      have h1 : 0 ≤ (R - 1) ^ 2 * (R + 2) := by nlinarith
      have h2 : R * (R ^ 2 - 1 - (2 - 2 * R⁻¹)) = (R - 1) ^ 2 * (R + 2) := by
        field_simp [hR_pos.ne']; ring
      nlinarith
    have hsq_le : dist (T x) x ^ 2 ≤ (δ * ‖V (x : E3)‖) ^ 2 := by
      rw [hdist_sq]; nlinarith
    nlinarith [dist_nonneg (x := T x) (y := x), mul_nonneg hδ_pos.le (norm_nonneg (V (x : E3)))]
  have hT_dist_lt : ∀ x : S2, dist (T x) x < r / 2 := fun x =>
    calc dist (T x) x ≤ δ * ‖V (x : E3)‖ := hT_dist x
      _ ≤ δ * B_V := mul_le_mul_of_nonneg_left (hBV_le x) hδ_pos.le
      _ < r / 2 := hδBV_lt
  refine ⟨δ, hδ_pos, T, hT_cont, hT_dist_lt, ?_⟩
  intro x
  let u : E3 := V (x : E3)
  let γ : ℝ → E3 := fun t => (x : E3) + t • u
  let φ : ℝ → ℝ := fun t => hExt (γ t)
  have hγ_ann : ∀ t ∈ Set.Icc (0 : ℝ) δ, γ t ∈ K_ann := by
    intro t ht
    have hge1 : 1 ≤ ‖γ t‖ := hstep_norm_ge1 x t
    have hsq : ‖γ t‖ ^ 2 = 1 + t ^ 2 * ‖u‖ ^ 2 := by
      dsimp only [γ, u]
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere x,
        real_inner_comm (x : E3) (V (x : E3)), hV_orth x]
      simp only [conj_trivial, mul_zero, add_zero, zero_add]
      ring
    have htu : t * ‖u‖ ≤ 1 := by
      have h1 : t * ‖u‖ ≤ δ * B_V :=
        mul_le_mul ht.2 (hBV_le x) (norm_nonneg u) hδ_pos.le
      linarith
    have hle2 : ‖γ t‖ ≤ 2 := by
      have hsq_le : ‖γ t‖ ^ 2 ≤ 4 := by
        have : (t * ‖u‖) ^ 2 ≤ 1 := by nlinarith [mul_nonneg ht.1 (norm_nonneg u)]
        nlinarith
      nlinarith [norm_nonneg (γ t)]
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hle2
    · rw [Metric.mem_ball, dist_zero_right]; linarith
  have hγ_nz : ∀ t ∈ Set.Icc (0 : ℝ) δ, γ t ≠ 0 := fun t ht =>
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (hstep_norm_ge1 x t))
  have hγ_d : ∀ t : ℝ, HasDerivAt γ u t := fun t => by
    have h1 := ((hasDerivAt_id t).smul_const u).const_add (x : E3)
    rwa [one_smul] at h1
  have hφ_d : ∀ t ∈ Set.Icc (0 : ℝ) δ, HasDerivAt φ (fderiv ℝ hExt (γ t) u) t := fun t ht =>
    ((hhExt_c2 (γ t) (hγ_nz t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hγ_d t)
  have hφ'_d : ∀ t ∈ Set.Icc (0 : ℝ) δ,
      HasDerivAt (fun s => fderiv ℝ hExt (γ s) u) (fderiv ℝ (fderiv ℝ hExt) (γ t) u u) t := by
    intro t ht
    have hc1 : ContDiffAt ℝ 1 (fderiv ℝ hExt) (γ t) :=
      (hhExt_c2 (γ t) (hγ_nz t ht)).fderiv_right (by norm_num)
    have h1 : HasFDerivAt (fun z => fderiv ℝ hExt z u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ hExt) (γ t))) (γ t) :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (γ t)
        (hc1.differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt t (hγ_d t)
  have hφ'_ge : ∀ t ∈ Set.Icc (0 : ℝ) δ, (1 / 2) * ‖u‖ ^ 2 ≤ fderiv ℝ hExt (γ t) u := by
    intro t ht
    have hφ'0 : fderiv ℝ hExt (γ 0) u = ‖u‖ ^ 2 := by
      have h0 : γ 0 = (x : E3) := by simp [γ]
      rw [h0, ← hV_inner (x : E3) (ne_zero_of_mem_unit_sphere x) u, real_inner_self_eq_norm_sq]
    by_cases ht0 : t = 0
    · rw [ht0, hφ'0]; nlinarith [sq_nonneg ‖u‖]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hcont : ContinuousOn (fun s => fderiv ℝ hExt (γ s) u) (Set.Icc 0 t) :=
        fun s hs => (hφ'_d s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt (fun s => fderiv ℝ hExt (γ s) u) (fderiv ℝ (fderiv ℝ hExt) (γ s) u u) s :=
        fun s hs => hφ'_d s ⟨hs.1.le, hs.2.le.trans ht.2⟩
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s => fderiv ℝ hExt (γ s) u)
        (fun s => fderiv ℝ (fderiv ℝ hExt) (γ s) u u) ht_pos hcont hderiv
      have hc_mem : c ∈ Set.Icc (0 : ℝ) δ := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      have hbound : |fderiv ℝ (fderiv ℝ hExt) (γ c) u u| ≤ M * ‖u‖ ^ 2 := by
        have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ hExt) (γ c) u) u
        have h2 := ContinuousLinearMap.le_opNorm (fderiv ℝ (fderiv ℝ hExt) (γ c)) u
        have h3 : ‖fderiv ℝ (fderiv ℝ hExt) (γ c) u u‖ ≤
            ‖fderiv ℝ (fderiv ℝ hExt) (γ c)‖ * ‖u‖ * ‖u‖ :=
          h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg u))
        have hM := hM_le (γ c) (hγ_ann c hc_mem)
        rw [Real.norm_eq_abs] at h3
        nlinarith [sq_nonneg ‖u‖]
      have hdiff : fderiv ℝ hExt (γ t) u - fderiv ℝ hExt (γ 0) u =
          t * fderiv ℝ (fderiv ℝ hExt) (γ c) u u := by
        rw [sub_zero] at hslope
        have := congr_arg (fun z => t * z) hslope
        field_simp [ht_pos.ne'] at this
        linarith
      have habs := neg_abs_le (fderiv ℝ (fderiv ℝ hExt) (γ c) u u)
      rw [hφ'0] at hdiff
      have htM : t * M ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right ht.2 (by linarith : (0 : ℝ) ≤ M)
        linarith
      nlinarith [sq_nonneg ‖u‖]
  have hφ_cont : ContinuousOn φ (Set.Icc 0 δ) :=
    fun s hs => (hφ_d s hs).continuousAt.continuousWithinAt
  have hφ_deriv : ∀ s ∈ Set.Ioo 0 δ, HasDerivAt φ (fderiv ℝ hExt (γ s) u) s :=
    fun s hs => hφ_d s ⟨hs.1.le, hs.2.le⟩
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun s => fderiv ℝ hExt (γ s) u)
    hδ_pos hφ_cont hφ_deriv
  have hge := hφ'_ge c ⟨hc.1.le, hc.2.le⟩
  have hdiff : φ δ - φ 0 = δ * fderiv ℝ hExt (γ c) u := by
    rw [sub_zero] at hslope
    have := congr_arg (fun z => δ * z) hslope
    field_simp [hδ_pos.ne'] at this
    linarith
  have hφ0 : φ 0 = h x := by
    have hx_ne : (x : E3) ≠ 0 := ne_zero_of_mem_unit_sphere x
    dsimp only [φ, γ, hExt, radialExtend]
    rw [zero_smul, add_zero, dif_neg hx_ne]
    congr 1; apply Subtype.ext; simp [norm_eq_of_mem_sphere x]
  have hφδ : φ δ = h (T x) := by
    dsimp only [φ, γ, u, hExt, radialExtend, T]
    rw [dif_neg (hstep_ne x)]
  rw [hφ0, hφδ] at hdiff
  nlinarith

private lemma exists_pos_le_on_finite {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (hf : ∀ a ∈ s, 0 < f a) :
    ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, r ≤ f a := by
  revert hf
  refine Set.Finite.induction_on s hs ?_ ?_
  · intro _
    exact ⟨1, zero_lt_one, fun _ h => False.elim h⟩
  · intro a t _ _ ih hft
    obtain ⟨r, hr_pos, hr⟩ := ih (fun b hb => hft b (Set.mem_insert_of_mem a hb))
    refine ⟨min (f a) r, lt_min (hft a (Set.mem_insert a t)) hr_pos, fun b hb => ?_⟩
    rcases Set.mem_insert_iff.mp hb with rfl | hbt
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hr b hbt)

private lemma exists_uniform_crit_radius
    {h : S2 → ℝ} {P Q : Set S2}
    (hP_fin : P.Finite) (hQ_fin : Q.Finite)
    (hP_max : ∀ p ∈ P, ∃ r > 0, ∀ q : S2, dist q p ≤ r → q ≠ p → h q < h p)
    (hQ_min : ∀ q ∈ Q, ∃ r > 0, ∀ x : S2, dist x q ≤ r → x ≠ q → h q < h x) :
    ∃ r : ℝ, 0 < r ∧
      (∀ c₁ ∈ P ∪ Q, ∀ c₂ ∈ P ∪ Q, c₁ ≠ c₂ → 2 * r < dist c₁ c₂) ∧
      (∀ p ∈ P, ∀ q : S2, dist q p ≤ r → q ≠ p → h q < h p) ∧
      (∀ q ∈ Q, ∀ x : S2, dist x q ≤ r → x ≠ q → h q < h x) := by
  have hCrit_fin : (P ∪ Q).Finite := hP_fin.union hQ_fin
  let S_pairs : Set (S2 × S2) := {z | z.1 ∈ P ∪ Q ∧ z.2 ∈ P ∪ Q ∧ z.1 ≠ z.2}
  have hSpairs_fin : S_pairs.Finite :=
    (hCrit_fin.prod hCrit_fin).subset (fun _ hz => ⟨hz.1, hz.2.1⟩)
  obtain ⟨dmin, hdmin_pos, hdmin_le⟩ :=
    exists_pos_le_on_finite hSpairs_fin (fun z => dist z.1 z.2)
      (fun z hz => dist_pos.mpr hz.2.2)
  have hP_fn : ∀ p : S2, ∃ rp : ℝ, 0 < rp ∧ (p ∈ P → ∀ q : S2, dist q p ≤ rp → q ≠ p → h q < h p) := by
    intro p
    by_cases hp : p ∈ P
    · obtain ⟨rp, hrp_pos, hrp⟩ := hP_max p hp
      exact ⟨rp, hrp_pos, fun _ => hrp⟩
    · exact ⟨1, zero_lt_one, fun h' => False.elim (hp h')⟩
  have hQ_fn : ∀ q : S2, ∃ rq : ℝ, 0 < rq ∧ (q ∈ Q → ∀ x : S2, dist x q ≤ rq → x ≠ q → h q < h x) := by
    intro q
    by_cases hq : q ∈ Q
    · obtain ⟨rq, hrq_pos, hrq⟩ := hQ_min q hq
      exact ⟨rq, hrq_pos, fun _ => hrq⟩
    · exact ⟨1, zero_lt_one, fun h' => False.elim (hq h')⟩
  choose rp hrp_pos hrp using hP_fn
  choose rq hrq_pos hrq using hQ_fn
  obtain ⟨rP, hrP_pos, hrP_le⟩ := exists_pos_le_on_finite hP_fin rp (fun p _ => hrp_pos p)
  obtain ⟨rQ, hrQ_pos, hrQ_le⟩ := exists_pos_le_on_finite hQ_fin rq (fun q _ => hrq_pos q)
  let r : ℝ := min (dmin / 3) (min rP rQ)
  have hr_pos : 0 < r := lt_min (by linarith) (lt_min hrP_pos hrQ_pos)
  refine ⟨r, hr_pos, ?_, ?_, ?_⟩
  · intro c₁ hc₁ c₂ hc₂ hne12
    have h1 : r ≤ dmin / 3 := min_le_left _ _
    have h2 : dmin ≤ dist c₁ c₂ := hdmin_le (c₁, c₂) ⟨hc₁, hc₂, hne12⟩
    linarith
  · intro p hp q hq hne
    have hr_le : r ≤ rp p := ((min_le_right _ _).trans (min_le_left _ _)).trans (hrP_le p hp)
    exact hrp p hp q (hq.trans hr_le) hne
  · intro q hq x hx hne
    have hr_le : r ≤ rq q := ((min_le_right _ _).trans (min_le_right _ _)).trans (hrQ_le q hq)
    exact hrq q hq x (hx.trans hr_le) hne

private lemma discrete_basin_unique_max
    {h gn : S2 → ℝ} {P Q : Set S2} {r δ : ℝ} {T : S2 → S2}
    (hh_cont : Continuous h)
    (hgn_cont : Continuous gn)
    (hT_cont : Continuous T)
    (hQ_fin : Q.Finite)
    (hPQ_disj : Disjoint P Q)
    (hr_pos : 0 < r)
    (hδ_pos : 0 < δ)
    (hgn_zero : ∀ x : S2, gn x = 0 ↔ x ∈ P ∨ x ∈ Q)
    (hr_sep : ∀ c₁ ∈ P ∪ Q, ∀ c₂ ∈ P ∪ Q, c₁ ≠ c₂ → 2 * r < dist c₁ c₂)
    (hr_P : ∀ p ∈ P, ∀ q : S2, dist q p ≤ r → q ≠ p → h q < h p)
    (hr_Q : ∀ q ∈ Q, ∀ x : S2, dist x q ≤ r → x ≠ q → h q < h x)
    (hT_dist_lt : ∀ x : S2, dist (T x) x < r / 2)
    (hT_ascent : ∀ x : S2, h x + (δ / 2) * (gn x) ^ 2 ≤ h (T x)) :
    ∃ p : S2, p ∈ P ∧ (∀ q ∈ P, q = p) ∧ (∀ q : S2, q ≠ p → h q < h p) := by
  have hT_mono : ∀ x : S2, h x ≤ h (T x) := fun x => by
    have := hT_ascent x
    nlinarith [sq_nonneg (gn x)]
  have hT_iter_mono : ∀ (x : S2) (m n : ℕ), m ≤ n → h (T^[m] x) ≤ h (T^[n] x) := by
    intro x m n hmn
    induction hmn with
    | refl => exact le_refl _
    | step _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hT_mono _)
  have hno_jump_Q : ∀ (q : S2), q ∈ Q → ∀ (x : S2), T x = q → x = q := by
    intro q hq x hTx
    by_contra hne
    have hdist : dist x q ≤ r := by
      have h1 : dist (T x) x < r / 2 := hT_dist_lt x
      rw [hTx, dist_comm] at h1
      linarith
    have hlt := hr_Q q hq x hdist hne
    have hle := hT_mono x
    rw [hTx] at hle
    linarith
  have hno_jump_Q_iter : ∀ (q : S2), q ∈ Q → ∀ (n : ℕ) (x : S2), T^[n] x = q → x = q := by
    intro q hq n
    induction n with
    | zero => intro x hx; exact hx
    | succ k ih =>
      intro x hx
      rw [Function.iterate_succ_apply'] at hx
      exact ih x (hno_jump_Q q hq (T^[k] x) hx)
  have hex_Up : ∀ p ∈ P, ∃ m : ℝ, m < h p ∧
      ∀ y : S2, r / 2 ≤ dist y p → dist y p ≤ r → h y ≤ m := by
    intro p hp
    let Ap : Set S2 := {y : S2 | r / 2 ≤ dist y p ∧ dist y p ≤ r}
    have hAp_closed : IsClosed Ap :=
      (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)
    have hAp_comp : IsCompact Ap := hAp_closed.isCompact
    by_cases hne : Ap.Nonempty
    · obtain ⟨y₀, hy₀, hy₀_max⟩ := hAp_comp.exists_isMaxOn hne hh_cont.continuousOn
      have hy₀_ne : y₀ ≠ p := by
        intro heq
        have := hy₀.1
        rw [heq, dist_self] at this
        linarith
      exact ⟨h y₀, hr_P p hp y₀ hy₀.2 hy₀_ne, fun y h1 h2 => hy₀_max ⟨h1, h2⟩⟩
    · exact ⟨h p - 1, by linarith, fun y h1 h2 => False.elim (hne ⟨y, h1, h2⟩)⟩
  choose mp hmp_lt hmp_le using hex_Up
  let U : (p : S2) → p ∈ P → Set S2 := fun p hp =>
    {y : S2 | dist y p < r / 2 ∧ mp p hp < h y}
  have hU_open : ∀ p (hp : p ∈ P), IsOpen (U p hp) := fun p hp =>
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const hh_cont)
  have hU_mem : ∀ p (hp : p ∈ P), p ∈ U p hp := fun p hp =>
    ⟨by rw [dist_self]; linarith, hmp_lt p hp⟩
  have hU_inv : ∀ p (hp : p ∈ P) (y : S2), y ∈ U p hp → T y ∈ U p hp := by
    intro p hp y hy
    have hdist_r : dist (T y) p < r :=
      calc dist (T y) p ≤ dist (T y) y + dist y p := dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add (hT_dist_lt y) hy.1
        _ = r := by ring
    have hh_gt : mp p hp < h (T y) := lt_of_lt_of_le hy.2 (hT_mono y)
    refine ⟨?_, hh_gt⟩
    by_contra hge
    push Not at hge
    have hle := hmp_le p hp (T y) hge hdist_r.le
    linarith
  have hU_inv_iter : ∀ p (hp : p ∈ P) (n : ℕ) (y : S2), y ∈ U p hp → T^[n] y ∈ U p hp := by
    intro p hp n
    induction n with
    | zero => intro y hy; exact hy
    | succ k ih =>
      intro y hy
      rw [Function.iterate_succ_apply']
      exact hU_inv p hp _ (ih y hy)
  have hU_disj : ∀ p₁ (hp₁ : p₁ ∈ P) p₂ (hp₂ : p₂ ∈ P), p₁ ≠ p₂ → Disjoint (U p₁ hp₁) (U p₂ hp₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    have hsep := hr_sep p₁ (Or.inl hp₁) p₂ (Or.inl hp₂) hne
    have htri : dist p₁ p₂ ≤ dist p₁ y + dist y p₂ := dist_triangle _ _ _
    rw [dist_comm p₁ y] at htri
    linarith [hy₁.1, hy₂.1]
  have hglobal_max_ex : ∃ q₀ : S2, IsMaxOn h Set.univ q₀ := by
    obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMaxOn isConnected_S2_univ.nonempty
      hh_cont.continuousOn
    exact ⟨q₀, hq₀⟩
  obtain ⟨q_max, hq_max⟩ := hglobal_max_ex
  have hmax_mem_P : ∀ q : S2, IsMaxOn h Set.univ q → q ∈ P := by
    intro q hq
    have hgnq : gn q = 0 := by
      have h1 : h q + (δ / 2) * (gn q) ^ 2 ≤ h (T q) := hT_ascent q
      have h2 : h (T q) ≤ h q := hq (Set.mem_univ (T q))
      have h3 : (gn q) ^ 2 = 0 := by nlinarith [sq_nonneg (gn q)]
      exact sq_eq_zero_iff.mp h3
    rcases (hgn_zero q).mp hgnq with hqP | hqQ
    · exact hqP
    · exfalso
      obtain ⟨y, hy_dist, hy_ne⟩ := exists_ne_in_ball_S2 q hr_pos
      have hlt := hr_Q q hqQ y hy_dist.le hy_ne
      have hle : h y ≤ h q := hq (Set.mem_univ y)
      linarith
  have hcover : ∀ x : S2, x ∉ Q → ∃ p : S2, ∃ hp : p ∈ P, ∃ n : ℕ, T^[n] x ∈ U p hp := by
    intro x hxQ
    let seq : ℕ → S2 := fun n => T^[n] x
    have hseq_mono : Monotone (fun n => h (seq n)) := fun m n hmn => hT_iter_mono x m n hmn
    have hbdd : BddAbove (Set.range (fun n => h (seq n))) :=
      ⟨h q_max, by rintro _ ⟨n, rfl⟩; exact hq_max (Set.mem_univ _)⟩
    have hlim_h : Tendsto (fun n => h (seq n)) atTop (nhds (⨆ n, h (seq n))) :=
      tendsto_atTop_ciSup hseq_mono hbdd
    have hdiff_zero : Tendsto (fun n => h (seq (n + 1)) - h (seq n)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => h (seq (n + 1))) atTop (nhds (⨆ n, h (seq n))) :=
        hlim_h.comp (tendsto_add_atTop_nat 1)
      simpa using h1.sub hlim_h
    have hgn_sq_zero : Tendsto (fun n => (gn (seq n)) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun n => sq_nonneg _) (fun n => ?_)
        (by simpa using hdiff_zero.const_mul (2 / δ))
      have hasc := hT_ascent (seq n)
      have hsucc : T (seq n) = seq (n + 1) := (Function.iterate_succ_apply' T n x).symm
      rw [hsucc] at hasc
      have h1 : (δ / 2) * (gn (seq n)) ^ 2 ≤ h (seq (n + 1)) - h (seq n) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / δ)
      have h3 : 2 / δ * (δ / 2 * (gn (seq n)) ^ 2) = (gn (seq n)) ^ 2 := by
        field_simp [hδ_pos.ne']
      linarith
    obtain ⟨c, -, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (seq n))
    have hgnc0 : gn c = 0 := by
      have h1 : Tendsto (fun k => (gn (seq (φ k))) ^ 2) atTop (nhds ((gn c) ^ 2)) :=
        ((hgn_cont.pow 2).tendsto c).comp hφ_lim
      have h2 : Tendsto (fun k => (gn (seq (φ k))) ^ 2) atTop (nhds 0) :=
        hgn_sq_zero.comp hφ_mono.tendsto_atTop
      exact sq_eq_zero_iff.mp (tendsto_nhds_unique h1 h2)
    rcases (hgn_zero c).mp hgnc0 with hcP | hcQ
    · have hmem : ∀ᶠ k in atTop, seq (φ k) ∈ U c hcP :=
        hφ_lim ((hU_open c hcP).mem_nhds (hU_mem c hcP))
      obtain ⟨k, hk⟩ := hmem.exists
      exact ⟨c, hcP, φ k, hk⟩
    · exfalso
      have hhc_eq : h c = ⨆ n, h (seq n) := by
        have h1 : Tendsto (fun k => h (seq (φ k))) atTop (nhds (h c)) :=
          (hh_cont.tendsto c).comp hφ_lim
        have h2 : Tendsto (fun k => h (seq (φ k))) atTop (nhds (⨆ n, h (seq n))) :=
          hlim_h.comp hφ_mono.tendsto_atTop
        exact tendsto_nhds_unique h1 h2
      have hmem : ∀ᶠ k in atTop, seq (φ k) ∈ Metric.ball c r :=
        hφ_lim (Metric.ball_mem_nhds c hr_pos)
      obtain ⟨k, hk⟩ := hmem.exists
      have hle_c : h (seq (φ k)) ≤ h c := by
        rw [hhc_eq]
        exact le_ciSup hbdd (φ k)
      have heq_c : seq (φ k) = c := by
        by_contra hne
        have hlt := hr_Q c hcQ (seq (φ k)) (le_of_lt (Metric.mem_ball.mp hk)) hne
        linarith
      have hx_eq_c : x = c := hno_jump_Q_iter c hcQ (φ k) x heq_c
      exact hxQ (hx_eq_c ▸ hcQ)
  have hp₀ : q_max ∈ P := hmax_mem_P q_max hq_max
  let W : (p : S2) → p ∈ P → Set S2 := fun p hp => ⋃ n : ℕ, (T^[n]) ⁻¹' (U p hp)
  have hW_open : ∀ p (hp : p ∈ P), IsOpen (W p hp) := fun p hp =>
    isOpen_iUnion fun n => (hU_open p hp).preimage (hT_cont.iterate n)
  have hW_mem : ∀ p (hp : p ∈ P), p ∈ W p hp := fun p hp =>
    Set.mem_iUnion.mpr ⟨0, hU_mem p hp⟩
  have hW_disj : ∀ p₁ (hp₁ : p₁ ∈ P) p₂ (hp₂ : p₂ ∈ P), p₁ ≠ p₂ →
      Disjoint (W p₁ hp₁) (W p₂ hp₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨n₁, hn₁⟩ := Set.mem_iUnion.mp hx₁
    obtain ⟨n₂, hn₂⟩ := Set.mem_iUnion.mp hx₂
    let N := max n₁ n₂
    have hN1 : T^[N] x ∈ U p₁ hp₁ := by
      have heq : T^[N] x = T^[N - n₁] (T^[n₁] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_max_left n₁ n₂)]
      rw [heq]
      exact hU_inv_iter p₁ hp₁ (N - n₁) _ hn₁
    have hN2 : T^[N] x ∈ U p₂ hp₂ := by
      have heq : T^[N] x = T^[N - n₂] (T^[n₂] x) := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_max_right n₁ n₂)]
      rw [heq]
      exact hU_inv_iter p₂ hp₂ (N - n₂) _ hn₂
    exact Set.disjoint_left.mp (hU_disj p₁ hp₁ p₂ hp₂ hne) hN1 hN2
  have hP_uniq : ∀ q : S2, q ∈ P → q = q_max := by
    intro q hq
    by_contra hne
    let A : Set S2 := W q_max hp₀
    let Bset : Set S2 := ⋃ (p : S2) (hp : p ∈ P) (_ : p ≠ q_max), W p hp
    have hA_open : IsOpen A := hW_open q_max hp₀
    have hB_open : IsOpen Bset :=
      isOpen_iUnion fun p => isOpen_iUnion fun hp => isOpen_iUnion fun _ => hW_open p hp
    have hAB_cov : Qᶜ ⊆ A ∪ Bset := by
      intro x hx
      obtain ⟨p, hp, n, hn⟩ := hcover x hx
      by_cases hpp0 : p = q_max
      · left; subst hpp0; exact Set.mem_iUnion.mpr ⟨n, hn⟩
      · right; exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, Set.mem_iUnion.mpr
          ⟨hpp0, Set.mem_iUnion.mpr ⟨n, hn⟩⟩⟩⟩
    have hA_ne : (Qᶜ ∩ A).Nonempty :=
      ⟨q_max, Set.disjoint_left.mp hPQ_disj hp₀, hW_mem q_max hp₀⟩
    have hB_ne : (Qᶜ ∩ Bset).Nonempty :=
      ⟨q, Set.disjoint_left.mp hPQ_disj hq,
        Set.mem_iUnion.mpr ⟨q, Set.mem_iUnion.mpr ⟨hq, Set.mem_iUnion.mpr ⟨hne, hW_mem q hq⟩⟩⟩⟩
    have hQc_conn : IsConnected Qᶜ := isConnected_S2_compl_finite hQ_fin
    obtain ⟨z, -, hzA, hzB⟩ := hQc_conn.isPreconnected A Bset hA_open hB_open hAB_cov hA_ne hB_ne
    simp only [Bset, Set.mem_iUnion] at hzB
    obtain ⟨p, hp, hpp0, hzp⟩ := hzB
    exact Set.disjoint_left.mp (hW_disj q_max hp₀ p hp hpp0.symm) hzA hzp
  refine ⟨q_max, hp₀, hP_uniq, ?_⟩
  intro q hq_ne
  have hle : h q ≤ h q_max := hq_max (Set.mem_univ q)
  rcases hle.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso
    have hq_is_max : IsMaxOn h Set.univ q := fun z hz => by
      rw [heq]; exact hq_max hz
    exact hq_ne (hP_uniq q (hmax_mem_P q hq_is_max))

private lemma ascent_unique_max
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hB_sa : IsSelfAdjointEndom B)
    (hB_psd : IsPosSemidefEndom B)
    (hF_c3 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 3 F_B)
    (hN_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (v : S2)
    (hreg_pos : ∀ p : S2, N_B p = (v : E3) → Function.Injective (B p))
    (hreg_neg : ∀ p : S2, N_B p = -(v : E3) → Function.Injective (B p)) :
    ∃ p : S2,
      N_B p = (v : E3) ∧
      (∀ q : S2, N_B q = (v : E3) → q = p) ∧
      (∀ q : S2, q ≠ p → inner ℝ (F_B q) (v : E3) < inner ℝ (F_B p) (v : E3)) := by
  have hF_c2 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 2 F_B := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  let h : S2 → ℝ := fun q => inner ℝ (F_B q) (v : E3)
  have hh_md2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) 2 h := by
    have hlin : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) 2 (fun z : E3 => inner ℝ z (v : E3)) :=
      contMDiff_iff_contDiff.mpr (contDiff_id.inner ℝ contDiff_const)
    exact hlin.comp hF_c2
  obtain ⟨hV_cont, hV_orth, hV_zero⟩ := radial_grad_crit_iff hF_c2 hF_iso hN_unit v
  let P : Set S2 := {p : S2 | N_B p = (v : E3)}
  let Q : Set S2 := {q : S2 | N_B q = -(v : E3)}
  have hCrit_fin : ({p : S2 | N_B p = (v : E3) ∨ N_B p = -(v : E3)}).Finite :=
    finite_crit_N hN_c1 hF_iso (fun p => (hN_unit p).1) hWeing v hreg_pos hreg_neg
  have hP_fin : P.Finite := hCrit_fin.subset (fun _ hp => Or.inl hp)
  have hQ_fin : Q.Finite := hCrit_fin.subset (fun _ hq => Or.inr hq)
  have hPQ_disj : Disjoint P Q := by
    rw [Set.disjoint_left]
    intro p hp hq
    have hv_eq : (v : E3) = -(v : E3) := hp.symm.trans hq
    have h2 : (v : E3) = 0 := by
      have : (2 : ℝ) • (v : E3) = 0 := by
        rw [two_smul]
        have := congr_arg (fun z => z + (v : E3)) hv_eq
        simpa using this
      exact (smul_eq_zero.mp this).resolve_left (by norm_num)
    exact ne_zero_of_mem_unit_sphere v h2
  have hP_max : ∀ p ∈ P, ∃ r > 0, ∀ q : S2, dist q p ≤ r → q ≠ p → h q < h p := fun p hp =>
    strict_local_extremum_at_crit hB_sa hB_psd hF_c3 hN_c2 hF_iso hN_unit hWeing
      (v : E3) p hp (hreg_pos p hp)
  have hQ_min : ∀ q ∈ Q, ∃ r > 0, ∀ x : S2, dist x q ≤ r → x ≠ q → h q < h x := by
    intro q hq
    obtain ⟨r, hr_pos, hr⟩ := strict_local_extremum_at_crit hB_sa hB_psd hF_c3 hN_c2 hF_iso
      hN_unit hWeing (-(v : E3)) q hq (hreg_neg q hq)
    refine ⟨r, hr_pos, fun x hx hne => ?_⟩
    have hlt := hr x hx hne
    simp only [inner_neg_right] at hlt
    linarith
  obtain ⟨r, hr_pos, hr_sep, hr_P, hr_Q⟩ := exists_uniform_crit_radius hP_fin hQ_fin hP_max hQ_min
  obtain ⟨δ, hδ_pos, T, hT_cont, hT_dist_lt, hT_ascent⟩ :=
    exists_ascent_map hh_md2 hV_cont hV_orth hr_pos
  have hgn_zero : ∀ x : S2, ‖gradient (radialExtend h) (x : E3)‖ = 0 ↔ x ∈ P ∨ x ∈ Q := fun x => by
    rw [norm_eq_zero]
    exact hV_zero x
  exact discrete_basin_unique_max hh_md2.continuous hV_cont.norm hT_cont hQ_fin hPQ_disj
    hr_pos hδ_pos hgn_zero hr_sep hr_P hr_Q hT_dist_lt hT_ascent

theorem main_proof : OMA.R_mo_283568_R1_H2_R1_H2_R1.H1 := by
  intro _ _ B F_B N_B hB hF_c3 hN_c2 hF_iso hN_unit hWeing
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  have hreg := dense_regular_pair hN_c1 hF_iso (fun p => (hN_unit p).1) hWeing
  refine hreg.mono ?_
  intro v hv
  exact ascent_unique_max hB.2.1 hB.2.2.1 hF_c3 hN_c2 hF_iso hN_unit hWeing v hv.1 hv.2

end OMA.P_mo_283568_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_283568_R1_H2_R1_H2_R1_H1.main_proof

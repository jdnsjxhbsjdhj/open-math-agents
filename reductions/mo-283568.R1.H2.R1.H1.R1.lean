import OMAReductions.R_mo_283568_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H2.R1.H1` (Bonnet's Existence Theorem on `S²`).

We decompose global Bonnet existence on `S²` into two local/chart statements:
- `H1`: Single-chart Bonnet existence on the stereographic chart domain `(extChartAt (𝓡 2) p₀).source`
  (which is diffeomorphic to all of `ℝ²`), given any compatible initial position and adapted frame
  `(x₀, L₀, n₀)` at a point `q₀`.
- `H2`: Local/connected-overlap Bonnet uniqueness — any two `C³`/`C²` isometric immersions with
  the same shape operator `B` on an open connected subset `U ⊆ S²` that agree in value, derivative,
  and normal at one point `q₀ ∈ U` agree everywhere on `U`.

Inside this reduction file we prove unconditionally:
1. Explicit two-chart antipodal stereographic cover `U₁ = {pS}ᶜ`, `U₂ = {pN}ᶜ` of `S²` whose
   intersection `U₁ ∩ U₂` is open and connected (homeomorphic to `ℝ² \ {0}`).
2. Construction of a compatible initial adapted frame `(L₀, n₀)` at an equatorial point `q₀ ∈ U₁ ∩ U₂`.
3. Gluing of the two single-chart solutions `(F₁, N₁)` and `(F₂, N₂)` across `U₁ ∩ U₂` into a
   global `C³` isometric immersion `F : S² → ℝ³` with `C²` unit normal `N` and `dN = dF ∘ B`.
-/

namespace OMA.R_mo_283568_R1_H2_R1_H1_R1

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1 (Single-chart Bonnet existence): on any stereographic chart domain
`U = (extChartAt (𝓡 2) p₀).source ≅ ℝ²`, every intrinsic Gauss-Codazzi shape operator `B`
has a `C³` isometric immersion `(F_loc, N_loc)` matching any compatible initial data
`(x₀, L₀, n₀)` at a point `q₀ ∈ U`. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∀ (p₀ q₀ : S2), q₀ ∈ (extChartAt (𝓡 2) p₀).source →
    ∀ (x₀ : E3) (L₀ : TangentSpace (𝓡 2) q₀ →L[ℝ] E3) (n₀ : E3),
      (∀ u v : TangentSpace (𝓡 2) q₀, inner ℝ (L₀ u) (L₀ v) = inner ℝ u v) →
      ‖n₀‖ = 1 →
      (∀ v : TangentSpace (𝓡 2) q₀, inner ℝ n₀ (L₀ v) = 0) →
      ∃ F_loc N_loc : S2 → E3,
        ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F_loc (extChartAt (𝓡 2) p₀).source ∧
        ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N_loc (extChartAt (𝓡 2) p₀).source ∧
        (∀ p ∈ (extChartAt (𝓡 2) p₀).source, ∀ u v : TangentSpace (𝓡 2) p,
          inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p v) =
            inner ℝ u v) ∧
        (∀ p ∈ (extChartAt (𝓡 2) p₀).source, ‖N_loc p‖ = 1 ∧
          ∀ v : TangentSpace (𝓡 2) p,
            inner ℝ (N_loc p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p v) = 0) ∧
        (∀ p ∈ (extChartAt (𝓡 2) p₀).source, ∀ v : TangentSpace (𝓡 2) p,
          mfderiv (𝓡 2) 𝓘(ℝ, E3) N_loc p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p (B p v)) ∧
        F_loc q₀ = x₀ ∧
        (∀ v : TangentSpace (𝓡 2) q₀, mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc q₀ v = L₀ v) ∧
        N_loc q₀ = n₀

/-- Pillar 2 (Bonnet uniqueness on an open connected domain): any two `C³`/`C²` isometric
immersions with the same shape operator `B` on an open connected subset `U ⊆ S²` that agree
in value, derivative, and unit normal at one point `q₀ ∈ U` agree everywhere on `U`. -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∀ (U : Set S2), IsOpen U → IsConnected U →
    ∀ (q₀ : S2), q₀ ∈ U →
    ∀ (F₁ N₁ F₂ N₂ : S2 → E3),
      ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F₁ U →
      ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N₁ U →
      (∀ p ∈ U, ∀ u v : TangentSpace (𝓡 2) p,
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v) = inner ℝ u v) →
      (∀ p ∈ U, ‖N₁ p‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N₁ p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v) = 0) →
      (∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
        mfderiv (𝓡 2) 𝓘(ℝ, E3) N₁ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B p v)) →
      ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F₂ U →
      ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N₂ U →
      (∀ p ∈ U, ∀ u v : TangentSpace (𝓡 2) p,
        inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) = inner ℝ u v) →
      (∀ p ∈ U, ‖N₂ p‖ = 1 ∧
        ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N₂ p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) = 0) →
      (∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
        mfderiv (𝓡 2) 𝓘(ℝ, E3) N₂ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p (B p v)) →
      F₁ q₀ = F₂ q₀ →
      (∀ v : TangentSpace (𝓡 2) q₀,
        mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q₀ v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q₀ v) →
      N₁ q₀ = N₂ q₀ →
      ∀ p ∈ U, F₁ p = F₂ p ∧ N₁ p = N₂ p

section Helpers

private lemma extChartAt_source_S2 (p₀ : S2) :
    (extChartAt (𝓡 2) p₀).source = {-p₀}ᶜ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  rw [extChartAt_source]
  exact stereographic'_source (-p₀)

private lemma extChartAt_target_S2 (p₀ : S2) :
    (extChartAt (𝓡 2) p₀).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p₀)

private lemma exists_initial_frame
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)] (q₀ : S2) :
    ∃ (L₀ : TangentSpace (𝓡 2) q₀ →L[ℝ] E3) (n₀ : E3),
      (∀ u v : TangentSpace (𝓡 2) q₀, inner ℝ (L₀ u) (L₀ v) = inner ℝ u v) ∧
      ‖n₀‖ = 1 ∧
      (∀ v : TangentSpace (𝓡 2) q₀, inner ℝ n₀ (L₀ v) = 0) := by
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) q₀) :=
    inferInstanceAs (FiniteDimensional ℝ E2)
  have hdim : Module.finrank ℝ (TangentSpace (𝓡 2) q₀) = 2 := by
    show Module.finrank ℝ E2 = 2
    simp [E2]
  let ob : OrthonormalBasis (Fin 2) ℝ (TangentSpace (𝓡 2) q₀) :=
    (stdOrthonormalBasis ℝ (TangentSpace (𝓡 2) q₀)).reindex (finCongr hdim)
  let L₀ : TangentSpace (𝓡 2) q₀ →L[ℝ] E3 :=
    ((EuclideanSpace.proj (0 : Fin 2)).comp ob.repr.toContinuousLinearMap).smulRight (basisVec3 0) +
    ((EuclideanSpace.proj (1 : Fin 2)).comp ob.repr.toContinuousLinearMap).smulRight (basisVec3 1)
  refine ⟨L₀, basisVec3 2, ?_, ?_, ?_⟩
  · intro u v
    have hL : ∀ w : TangentSpace (𝓡 2) q₀,
        L₀ w = ob.repr w 0 • basisVec3 0 + ob.repr w 1 • basisVec3 1 := fun w => rfl
    rw [hL u, hL v, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
    have h00 : inner ℝ (basisVec3 0) (basisVec3 0) = 1 := by
      rw [real_inner_self_eq_norm_sq]; simp [basisVec3]
    have h11 : inner ℝ (basisVec3 1) (basisVec3 1) = 1 := by
      rw [real_inner_self_eq_norm_sq]; simp [basisVec3]
    have h01 : inner ℝ (basisVec3 0) (basisVec3 1) = 0 := by
      simp [basisVec3, EuclideanSpace.inner_single_left]
    have h10 : inner ℝ (basisVec3 1) (basisVec3 0) = 0 := by
      simp [basisVec3, EuclideanSpace.inner_single_left]
    rw [h00, h11, h01, h10]
    have hrep : inner ℝ u v = inner ℝ (ob.repr u) (ob.repr v) :=
      (ob.repr.inner_map_map u v).symm
    rw [hrep, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  · simp [basisVec3]
  · intro v
    have hL : L₀ v = ob.repr v 0 • basisVec3 0 + ob.repr v 1 • basisVec3 1 := rfl
    rw [hL, inner_add_right, inner_smul_right, inner_smul_right]
    have h20 : inner ℝ (basisVec3 2) (basisVec3 0) = 0 := by
      simp [basisVec3, EuclideanSpace.inner_single_left]
    have h21 : inner ℝ (basisVec3 2) (basisVec3 1) = 0 := by
      simp [basisVec3, EuclideanSpace.inner_single_left]
    rw [h20, h21]
    ring

end Helpers

theorem main : H1 → H2 → OMA.R_mo_283568_R1_H2_R1.H1 := by
  intro hExist hUniq _ _ B hB
  let pN : S2 := ⟨basisVec3 2, by simp [S2, basisVec3]⟩
  let pS : S2 := -pN
  let q₀ : S2 := ⟨basisVec3 0, by simp [S2, basisVec3]⟩
  have hpNS : pN ≠ pS := by
    intro h
    have h2 := congr_arg (fun x : S2 => (x : E3) 2) h
    have hS2 : (pS : E3) 2 = -(1 : ℝ) := by
      change (-(basisVec3 2) : E3) 2 = -1
      simp [basisVec3]
    have hN2 : (pN : E3) 2 = 1 := by simp [pN, basisVec3]
    linarith
  have hq₀_ne_pS : q₀ ≠ pS := by
    intro h
    have h2 := congr_arg (fun x : S2 => (x : E3) 2) h
    have hS2 : (pS : E3) 2 = -(1 : ℝ) := by
      change (-(basisVec3 2) : E3) 2 = -1
      simp [basisVec3]
    have hq2 : (q₀ : E3) 2 = 0 := by simp [q₀, basisVec3]
    linarith
  have hq₀_ne_pN : q₀ ≠ pN := by
    intro h
    have h2 := congr_arg (fun x : S2 => (x : E3) 2) h
    have hN2 : (pN : E3) 2 = 1 := by simp [pN, basisVec3]
    have hq2 : (q₀ : E3) 2 = 0 := by simp [q₀, basisVec3]
    linarith
  let U₁ : Set S2 := (extChartAt (𝓡 2) pN).source
  let U₂ : Set S2 := (extChartAt (𝓡 2) pS).source
  have hU₁_eq : U₁ = {pS}ᶜ := extChartAt_source_S2 pN
  have hU₂_eq : U₂ = {pN}ᶜ := by
    have h := extChartAt_source_S2 pS
    have hneg : -pS = pN := neg_neg pN
    rwa [hneg] at h
  have hU₁_open : IsOpen U₁ := isOpen_extChartAt_source pN
  have hU₂_open : IsOpen U₂ := isOpen_extChartAt_source pS
  have hq₀_U₁ : q₀ ∈ U₁ := by rw [hU₁_eq]; exact hq₀_ne_pS
  have hq₀_U₂ : q₀ ∈ U₂ := by rw [hU₂_eq]; exact hq₀_ne_pN
  have hcover : ∀ p : S2, p ∈ U₁ ∨ p ∈ U₂ := by
    intro p
    by_cases hp : p = pS
    · right; rw [hU₂_eq]; intro h; exact hpNS (h.symm.trans hp)
    · left; rw [hU₁_eq]; exact hp
  -- Show U₁ ∩ U₂ is connected via e₁.symm '' {e₁ pN}ᶜ
  have hU₁₂_open : IsOpen (U₁ ∩ U₂) := hU₁_open.inter hU₂_open
  have hU₁₂_conn : IsConnected (U₁ ∩ U₂) := by
    let e₁ := extChartAt (𝓡 2) pN
    have he₁_tgt : e₁.target = Set.univ := extChartAt_target_S2 pN
    have hpN_U₁ : pN ∈ U₁ := mem_extChartAt_source pN
    have himg : U₁ ∩ U₂ = e₁.symm '' {e₁ pN}ᶜ := by
      ext p
      constructor
      · rintro ⟨hp₁, hp₂⟩
        refine ⟨e₁ p, ?_, e₁.left_inv hp₁⟩
        intro heq
        have hp_eq : p = pN := by
          have := congr_arg e₁.symm heq
          rw [e₁.left_inv hp₁, e₁.left_inv hpN_U₁] at this
          exact this
        rw [hU₂_eq] at hp₂
        exact hp₂ hp_eq
      · rintro ⟨y, hy, rfl⟩
        have hy_tgt : y ∈ e₁.target := by rw [he₁_tgt]; trivial
        refine ⟨e₁.map_target hy_tgt, ?_⟩
        rw [hU₂_eq]
        intro heq
        apply hy
        have := congr_arg e₁ heq
        rw [e₁.right_inv hy_tgt] at this
        exact this
    rw [himg]
    have hrank : (1 : Cardinal) < Module.rank ℝ E2 := by
      rw [← Module.finrank_eq_rank]
      have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
      rw [hfin]
      norm_num
    have hcompl_conn : IsConnected ({e₁ pN}ᶜ : Set E2) :=
      isConnected_compl_singleton_of_one_lt_rank hrank (e₁ pN)
    have hcont : ContinuousOn e₁.symm {e₁ pN}ᶜ :=
      (continuousOn_extChartAt_symm pN).mono (by rw [he₁_tgt]; exact Set.subset_univ _)
    exact hcompl_conn.image e₁.symm hcont
  -- Construct initial adapted frame at q₀ and obtain chart solutions on U₁ and U₂
  obtain ⟨L₀, n₀, hL₀_iso, hn₀_norm, hn₀_orth⟩ := exists_initial_frame q₀
  obtain ⟨F₁, N₁, hF₁_c3, hN₁_c2, hF₁_iso, hN₁_unit, hWeing₁, hF₁_q₀, hdF₁_q₀, hN₁_q₀⟩ :=
    hExist B hB pN q₀ hq₀_U₁ 0 L₀ n₀ hL₀_iso hn₀_norm hn₀_orth
  obtain ⟨F₂, N₂, hF₂_c3, hN₂_c2, hF₂_iso, hN₂_unit, hWeing₂, hF₂_q₀, hdF₂_q₀, hN₂_q₀⟩ :=
    hExist B hB pS q₀ hq₀_U₂ 0 L₀ n₀ hL₀_iso hn₀_norm hn₀_orth
  -- Uniqueness on the open connected overlap U₁ ∩ U₂
  have hAgree : ∀ p ∈ U₁ ∩ U₂, F₁ p = F₂ p ∧ N₁ p = N₂ p :=
    hUniq B hB (U₁ ∩ U₂) hU₁₂_open hU₁₂_conn q₀ ⟨hq₀_U₁, hq₀_U₂⟩ F₁ N₁ F₂ N₂
      (hF₁_c3.mono Set.inter_subset_left)
      (hN₁_c2.mono Set.inter_subset_left)
      (fun p hp => hF₁_iso p hp.1)
      (fun p hp => hN₁_unit p hp.1)
      (fun p hp => hWeing₁ p hp.1)
      (hF₂_c3.mono Set.inter_subset_right)
      (hN₂_c2.mono Set.inter_subset_right)
      (fun p hp => hF₂_iso p hp.2)
      (fun p hp => hN₂_unit p hp.2)
      (fun p hp => hWeing₂ p hp.2)
      (hF₁_q₀.trans hF₂_q₀.symm)
      (fun v => (hdF₁_q₀ v).trans (hdF₂_q₀ v).symm)
      (hN₁_q₀.trans hN₂_q₀.symm)
  -- Glue F₁, F₂ and N₁, N₂ into global maps F, N : S2 → E3
  classical
  let F : S2 → E3 := fun p => if p ∈ U₁ then F₁ p else F₂ p
  let N : S2 → E3 := fun p => if p ∈ U₁ then N₁ p else N₂ p
  have hF_on_U₁ : ∀ p ∈ U₁, F p = F₁ p := fun p hp => if_pos hp
  have hN_on_U₁ : ∀ p ∈ U₁, N p = N₁ p := fun p hp => if_pos hp
  have hF_on_U₂ : ∀ p ∈ U₂, F p = F₂ p := by
    intro p hp
    dsimp only [F]
    split_ifs with hp₁
    · exact (hAgree p ⟨hp₁, hp⟩).1
    · rfl
  have hN_on_U₂ : ∀ p ∈ U₂, N p = N₂ p := by
    intro p hp
    dsimp only [N]
    split_ifs with hp₁
    · exact (hAgree p ⟨hp₁, hp⟩).2
    · rfl
  have hF_ev_U₁ : ∀ p ∈ U₁, F =ᶠ[𝓝 p] F₁ := fun p hp =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₁, hU₁_open.mem_nhds hp, fun q hq => hF_on_U₁ q hq⟩
  have hN_ev_U₁ : ∀ p ∈ U₁, N =ᶠ[𝓝 p] N₁ := fun p hp =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₁, hU₁_open.mem_nhds hp, fun q hq => hN_on_U₁ q hq⟩
  have hF_ev_U₂ : ∀ p ∈ U₂, F =ᶠ[𝓝 p] F₂ := fun p hp =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₂, hU₂_open.mem_nhds hp, fun q hq => hF_on_U₂ q hq⟩
  have hN_ev_U₂ : ∀ p ∈ U₂, N =ᶠ[𝓝 p] N₂ := fun p hp =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨U₂, hU₂_open.mem_nhds hp, fun q hq => hN_on_U₂ q hq⟩
  refine ⟨F, N, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rcases hcover p with hp₁ | hp₂
    · exact ((hF₁_c3 p hp₁).contMDiffAt (hU₁_open.mem_nhds hp₁)).congr_of_eventuallyEq (hF_ev_U₁ p hp₁)
    · exact ((hF₂_c3 p hp₂).contMDiffAt (hU₂_open.mem_nhds hp₂)).congr_of_eventuallyEq (hF_ev_U₂ p hp₂)
  · intro p
    rcases hcover p with hp₁ | hp₂
    · exact ((hN₁_c2 p hp₁).contMDiffAt (hU₁_open.mem_nhds hp₁)).congr_of_eventuallyEq (hN_ev_U₁ p hp₁)
    · exact ((hN₂_c2 p hp₂).contMDiffAt (hU₂_open.mem_nhds hp₂)).congr_of_eventuallyEq (hN_ev_U₂ p hp₂)
  · intro p u v
    rcases hcover p with hp₁ | hp₂
    · rw [(hF_ev_U₁ p hp₁).mfderiv_eq]; exact hF₁_iso p hp₁ u v
    · rw [(hF_ev_U₂ p hp₂).mfderiv_eq]; exact hF₂_iso p hp₂ u v
  · intro p
    rcases hcover p with hp₁ | hp₂
    · rw [hN_on_U₁ p hp₁, (hF_ev_U₁ p hp₁).mfderiv_eq]; exact hN₁_unit p hp₁
    · rw [hN_on_U₂ p hp₂, (hF_ev_U₂ p hp₂).mfderiv_eq]; exact hN₂_unit p hp₂
  · intro p v
    rcases hcover p with hp₁ | hp₂
    · rw [(hN_ev_U₁ p hp₁).mfderiv_eq, (hF_ev_U₁ p hp₁).mfderiv_eq]; exact hWeing₁ p hp₁ v
    · rw [(hN_ev_U₂ p hp₂).mfderiv_eq, (hF_ev_U₂ p hp₂).mfderiv_eq]; exact hWeing₂ p hp₂ v

end OMA.R_mo_283568_R1_H2_R1_H1_R1

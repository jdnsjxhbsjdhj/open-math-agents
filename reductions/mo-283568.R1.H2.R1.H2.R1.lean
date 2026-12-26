import OMAReductions.R_mo_283568_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H2.R1.H2` (Sacksteder / Chern-Lashof global convexity).

We decompose `OMA.R_mo_283568_R1_H2_R1.H2` into two independent classical lemmas:
- `H1`: Regular-direction Morse univalence — for any `C³` isometric immersion `(F_B, N_B)`
  realizing `IsIntrinsicShapeOperator B` on `(S², g)`, a dense set of unit directions `v ∈ S²`
  has a unique Gauss preimage `p` which is also the unique global maximizer of `q ↦ ⟪F_B q, v⟫`.
- `H2`: Flat-region interior exclusion — if `K_B = closedConvexHull ℝ (Set.range F_B)` has
  nonempty interior and `det B_p = 0` whenever `F_B p ∈ interior K_B`, then `F_B` maps all of
  `S²` into `frontier K_B`.

Inside this reduction file we prove unconditionally:
1. `K_B = closedConvexHull ℝ (Set.range F_B)` is compact, convex, and has nonempty interior
   (if `Set.range F_B` lay in an affine hyperplane, the max-distance point forces `F_B` constant).
2. From `H1` and the inverse function theorem on `N_B`, every `p` with `F_B p ∈ interior K_B`
   satisfies `det B_p = 0`.
3. From `F_B(S²) ⊆ frontier K_B` and one singleton fiber (given by `H1`), radial projection
   from an interior point `x₀ ∈ interior K_B` gives a local homeomorphism `G : S² → S²`, hence
   a covering map with a singleton fiber over connected `S²`, hence a bijection; therefore `F_B`
   is injective and `Set.range F_B = frontier K_B`.
-/

namespace OMA.R_mo_283568_R1_H2_R1_H2_R1

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1 Bundle Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1 (Regular-direction Morse univalence): for every `C³` isometric immersion `(F_B, N_B)`
of `(S², g)` realizing a positive-semidefinite Gauss-Codazzi shape operator `B`, there is a dense
set of unit directions `v ∈ S²` having a unique Gauss preimage `p` which is also the unique
strict global maximizer of the height function `q ↦ ⟪F_B q, v⟫`. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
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
    Dense {v : S2 | ∃ p : S2,
      N_B p = (v : E3) ∧
      (∀ q : S2, N_B q = (v : E3) → q = p) ∧
      (∀ q : S2, q ≠ p → inner ℝ (F_B q) (v : E3) < inner ℝ (F_B p) (v : E3))}

/-- Pillar 2 (Flat-region interior exclusion): if `K_B = closedConvexHull ℝ (Set.range F_B)` has
nonempty interior and `det B_p = 0` at every point `p` mapped into `interior K_B`, then `F_B`
maps all of `S²` into `frontier K_B`. -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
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
    (interior (closedConvexHull ℝ (Set.range F_B))).Nonempty →
    (∀ p : S2, F_B p ∈ interior (closedConvexHull ℝ (Set.range F_B)) →
      (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0) →
    ∀ p : S2, F_B p ∈ frontier (closedConvexHull ℝ (Set.range F_B))

section Helpers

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

private lemma isCompact_closedConvexHull_range
    {F_B : S2 → E3} (hF_cont : Continuous F_B) :
    IsCompact (closedConvexHull ℝ (Set.range F_B)) := by
  have hcomp : IsCompact (Set.range F_B) := isCompact_range hF_cont
  have hbdd : Bornology.IsBounded (closedConvexHull ℝ (Set.range F_B)) := by
    rw [closedConvexHull_eq_closure_convexHull]
    exact (isBounded_convexHull.mpr hcomp.isBounded).closure
  exact Metric.isCompact_of_isClosed_isBounded isClosed_closedConvexHull hbdd

private lemma nonempty_interior_closedConvexHull_range
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {F_B : S2 → E3}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v) :
    (interior (closedConvexHull ℝ (Set.range F_B))).Nonempty := by
  have hsub : interior (convexHull ℝ (Set.range F_B)) ⊆
      interior (closedConvexHull ℝ (Set.range F_B)) :=
    interior_mono convexHull_subset_closedConvexHull
  suffices h : (interior (convexHull ℝ (Set.range F_B))).Nonempty from h.mono hsub
  rw [interior_convexHull_nonempty_iff_affineSpan_eq_top]
  by_contra hne_top
  have hS2_ne : (Set.univ : Set S2).Nonempty := isConnected_S2_univ.nonempty
  obtain ⟨p₁, -⟩ := isConnected_S2_univ.nonempty
  let c : E3 := F_B p₁
  let A : AffineSubspace ℝ E3 := affineSpan ℝ (Set.range F_B)
  have hcA : c ∈ A := subset_affineSpan ℝ (Set.range F_B) ⟨p₁, rfl⟩
  have hdir_ne_top : A.direction ≠ ⊤ := by
    intro htop
    exact hne_top ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨c, hcA⟩).mp htop)
  have horth_ne_bot : A.directionᗮ ≠ ⊥ := by
    intro hbot
    apply hdir_ne_top
    have h1 := Submodule.orthogonal_orthogonal A.direction
    rw [← h1, hbot]
    ext x
    simp
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
  let w : E3 := ‖w₀‖⁻¹ • w₀
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)
  have hw_orth_range : ∀ p : S2, inner ℝ (F_B p - c) w = 0 := by
    intro p
    have hpA : F_B p ∈ A := subset_affineSpan ℝ (Set.range F_B) ⟨p, rfl⟩
    have hdiff : F_B p - c ∈ A.direction := AffineSubspace.vsub_mem_direction hpA hcA
    have h0 : inner ℝ (F_B p - c) w₀ = 0 := by
      rw [Submodule.mem_orthogonal] at hw₀_mem
      exact hw₀_mem (F_B p - c) hdiff
    dsimp only [w]
    rw [inner_smul_right, h0, mul_zero]
  -- Maximize ‖F_B p - c‖² on compact S2
  have hdist_cont : Continuous (fun p : S2 => ‖F_B p - c‖ ^ 2) :=
    ((hF_c1.continuous.sub continuous_const).norm).pow 2
  obtain ⟨p₀, -, hp₀_max⟩ := isCompact_univ.exists_isMaxOn hS2_ne hdist_cont.continuousOn
  let e := extChartAt (𝓡 2) p₀
  let y₀ : E2 := e p₀
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
  have hsymm_y₀ : e.symm y₀ = p₀ := e.left_inv (mem_extChartAt_source p₀)
  have hF_diff : DifferentiableAt ℝ (F_B ∘ e.symm) y₀ :=
    (contDiffAt_comp_extChartAt_symm_E3 hF_c1 p₀ hy₀).differentiableAt (by simp)
  have hderiv_orth : ∀ v : TangentSpace (𝓡 2) p₀,
      inner ℝ (F_B p₀ - c) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v) = 0 := by
    intro v
    let u : E2 := v
    let γ : ℝ → E2 := fun t => y₀ + t • u
    let f₁ : ℝ → E3 := fun t => (F_B ∘ e.symm) (γ t) - c
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hγ_d : HasDerivAt γ u 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
      rwa [one_smul] at h
    have hf₁_d : HasDerivAt f₁ (fderiv ℝ (F_B ∘ e.symm) y₀ u) 0 := by
      have hFd : HasFDerivAt (F_B ∘ e.symm) (fderiv ℝ (F_B ∘ e.symm) y₀) (γ 0) := by
        rw [hγ0]; exact hF_diff.hasFDerivAt
      exact (hFd.comp_hasDerivAt 0 hγ_d).sub_const c
    have hsq_d : HasDerivAt (fun t => inner ℝ (f₁ t) (f₁ t))
        (2 * inner ℝ (f₁ 0) (fderiv ℝ (F_B ∘ e.symm) y₀ u)) 0 := by
      have h := hf₁_d.inner ℝ hf₁_d
      rw [real_inner_comm (f₁ 0) (fderiv ℝ (F_B ∘ e.symm) y₀ u), ← two_mul] at h
      exact h
    have hsq_max : IsLocalMax (fun t => inner ℝ (f₁ t) (f₁ t)) 0 := by
      refine Filter.Eventually.of_forall fun t => ?_
      have hle := hp₀_max (Set.mem_univ (e.symm (γ t)))
      simpa [f₁, γ, hsymm_y₀, real_inner_self_eq_norm_sq] using hle
    have h0 := hsq_max.hasDerivAt_eq_zero hsq_d
    have heval : fderiv ℝ (F_B ∘ e.symm) y₀ u = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v :=
      fderiv_comp_extChartAt_symm_self_E3 hF_c1 p₀ v
    have hf10 : f₁ 0 = F_B p₀ - c := by simp [f₁, γ, hsymm_y₀]
    rw [hf10, heval] at h0
    linarith
  have hw_orth_dF : ∀ v : TangentSpace (𝓡 2) p₀,
      inner ℝ w (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v) = 0 := by
    intro v
    let u : E2 := v
    let γ : ℝ → E2 := fun t => y₀ + t • u
    let φ : ℝ → ℝ := fun t => inner ℝ ((F_B ∘ e.symm) (γ t) - c) w
    have hγ0 : γ 0 = y₀ := by simp [γ]
    have hγ_d : HasDerivAt γ u 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
      rwa [one_smul] at h
    have hf₁_d : HasDerivAt (fun t => (F_B ∘ e.symm) (γ t) - c) (fderiv ℝ (F_B ∘ e.symm) y₀ u) 0 := by
      have hFd : HasFDerivAt (F_B ∘ e.symm) (fderiv ℝ (F_B ∘ e.symm) y₀) (γ 0) := by
        rw [hγ0]; exact hF_diff.hasFDerivAt
      exact (hFd.comp_hasDerivAt 0 hγ_d).sub_const c
    have hφ_d : HasDerivAt φ (inner ℝ (fderiv ℝ (F_B ∘ e.symm) y₀ u) w) 0 := by
      simpa [φ] using hf₁_d.inner ℝ (hasDerivAt_const (0 : ℝ) w)
    have hφ_const : φ = fun _ => 0 := by
      funext t; exact hw_orth_range (e.symm (γ t))
    have hφ_d0 : HasDerivAt φ 0 0 := by
      rw [hφ_const]; exact hasDerivAt_const 0 0
    have h0 : inner ℝ (fderiv ℝ (F_B ∘ e.symm) y₀ u) w = 0 := hφ_d.unique hφ_d0
    rw [fderiv_comp_extChartAt_symm_self_E3 hF_c1 p₀ v] at h0
    let z : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v
    change inner ℝ w z = 0
    rw [real_inner_comm]
    exact h0
  have hFp₀_eq : F_B p₀ - c = (inner ℝ (F_B p₀ - c) w) • w :=
    mem_orth_eq_smul_unit_aux (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀) (hF_iso p₀) hw_norm
      hw_orth_dF hderiv_orth
  rw [hw_orth_range p₀, zero_smul] at hFp₀_eq
  have hF_const : F_B = fun _ => c := by
    funext p
    have hle : ‖F_B p - c‖ ^ 2 ≤ ‖F_B p₀ - c‖ ^ 2 := hp₀_max (Set.mem_univ p)
    rw [hFp₀_eq, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at hle
    have hsq0 : ‖F_B p - c‖ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hnorm0 : ‖F_B p - c‖ = 0 := by nlinarith [norm_nonneg (F_B p - c), hsq0]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  -- Contradicts isometric immersion at p₀
  let v₀ : TangentSpace (𝓡 2) p₀ := basisVec2 0
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun z : E2 => z 0) h0
    simp [v₀, basisVec2] at h00
    change (1 : ℝ) = 0 at h00
    norm_num at h00
  have hv₀_pos : 0 < inner ℝ v₀ v₀ := real_inner_self_pos.mpr hv₀_ne
  have hdF_zero : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v₀ = 0 := by
    rw [← fderiv_comp_extChartAt_symm_self_E3 hF_c1 p₀ v₀]
    have hcomp : F_B ∘ e.symm = fun _ => c := by funext y; simp [hF_const]
    have hf0 : fderiv ℝ (F_B ∘ e.symm) (extChartAt (𝓡 2) p₀ p₀) = 0 := by
      rw [hcomp]
      exact (hasFDerivAt_const c (extChartAt (𝓡 2) p₀ p₀)).fderiv
    rw [hf0]
    rfl
  let z₀ : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ v₀
  have hz₀ : z₀ = 0 := hdF_zero
  have hiso : inner ℝ z₀ z₀ = inner ℝ v₀ v₀ := hF_iso p₀ v₀ v₀
  rw [hz₀, inner_zero_left] at hiso
  linarith

private lemma exists_openPartialHomeomorph_of_injective_mfderiv_coe
    {Φ : S2 → S2}
    (hΦ : ContMDiff (𝓡 2) (𝓡 2) 1 Φ)
    (p : S2)
    (hinj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => (Φ q : E3)) p)) :
    ∃ φ : OpenPartialHomeomorph S2 S2, p ∈ φ.source ∧ Set.EqOn Φ φ φ.source := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hΦ_diff : MDifferentiableAt (𝓡 2) (𝓡 2) Φ p := (hΦ p).mdifferentiableAt (by simp)
  have hcoe_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ p) :=
    (contMDiff_coe_sphere (n := 2) (m := (1 : ℕ∞)) (Φ p)).mdifferentiableAt (by simp)
  have hcomp : mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => (Φ q : E3)) p =
      (mfderiv (𝓡 2) 𝓘(ℝ, E3) (Subtype.val : S2 → E3) (Φ p)).comp (mfderiv (𝓡 2) (𝓡 2) Φ p) :=
    mfderiv_comp p hcoe_diff hΦ_diff
  have hmf_inj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) Φ p) := by
    intro u₁ u₂ h
    apply hinj
    rw [hcomp]
    simp [h]
  -- Convert mfderiv to a ContinuousLinearEquiv on E2
  let L : E2 →L[ℝ] E2 := mfderiv (𝓡 2) (𝓡 2) Φ p
  have hL_inj : Function.Injective L.toLinearMap := hmf_inj
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩
  let eL : E2 ≃L[ℝ] E2 := (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have heL_coe : (eL : E2 →L[ℝ] E2) = L := by
    ext x; rfl
  let c₁ : OpenPartialHomeomorph S2 E2 := chartAt E2 p
  let c₂ : OpenPartialHomeomorph S2 E2 := chartAt E2 (Φ p)
  let ψ : E2 → E2 := writtenInExtChartAt (𝓡 2) (𝓡 2) p Φ
  let y₀ : E2 := extChartAt (𝓡 2) p p
  have hψ_c1 : ContDiffAt ℝ 1 ψ y₀ := by
    have h := (contMDiffAt_iff.mp (hΦ p)).2
    exact h.contDiffAt (by simp [modelWithCornersSelf_coe])
  have hψ_fderiv : HasFDerivAt ψ (eL : E2 →L[ℝ] E2) y₀ := by
    rw [heL_coe]
    have h1 : fderiv ℝ ψ y₀ = L := by
      dsimp only [L]
      rw [hΦ_diff.mfderiv]
      simp [ψ, y₀, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rw [← h1]
    exact (hψ_c1.differentiableAt (by simp)).hasFDerivAt
  let h : OpenPartialHomeomorph E2 E2 := hψ_c1.toOpenPartialHomeomorph ψ hψ_fderiv (by simp)
  have hy₀_h : y₀ ∈ h.source := hψ_c1.mem_toOpenPartialHomeomorph_source hψ_fderiv (by simp)
  have h_coe : (h : E2 → E2) = ψ := hψ_c1.toOpenPartialHomeomorph_coe hψ_fderiv (by simp)
  -- Restrict h so its image stays inside c₂.target and preimage stays inside c₁.target ∩ ...
  let U_open : Set S2 := c₁.source ∩ Φ ⁻¹' c₂.source
  have hU_open : IsOpen U_open :=
    c₁.open_source.inter (c₂.open_source.preimage hΦ.continuous)
  let V : Set E2 := h.source ∩ c₁.target ∩ c₁.symm ⁻¹' U_open ∩ h ⁻¹' c₂.target
  have hV_open : IsOpen V := by
    have h1 : IsOpen (h.source ∩ c₁.target) := h.open_source.inter c₁.open_target
    have h2 : IsOpen (c₁.target ∩ c₁.symm ⁻¹' U_open) :=
      c₁.continuousOn_symm.isOpen_inter_preimage c₁.open_target hU_open
    have h3 : IsOpen (h.source ∩ h ⁻¹' c₂.target) :=
      h.continuousOn.isOpen_inter_preimage h.open_source c₂.open_target
    have heq : V = (h.source ∩ c₁.target) ∩ (c₁.target ∩ c₁.symm ⁻¹' U_open) ∩
        (h.source ∩ h ⁻¹' c₂.target) := by
      ext y; simp [V]; tauto
    rw [heq]
    exact (h1.inter h2).inter h3
  let h' : OpenPartialHomeomorph E2 E2 := h.restrOpen V hV_open
  let φ : OpenPartialHomeomorph S2 S2 := (c₁.trans h').trans c₂.symm
  have hp_c1 : p ∈ c₁.source := mem_chart_source E2 p
  have hp_c2 : Φ p ∈ c₂.source := mem_chart_source E2 (Φ p)
  have hy₀_eq : c₁ p = y₀ := rfl
  have hy₀_V : y₀ ∈ V := by
    refine ⟨⟨⟨hy₀_h, ?_⟩, ?_⟩, ?_⟩
    · rw [← hy₀_eq]; exact c₁.map_source hp_c1
    · simp only [Set.mem_preimage, U_open, Set.mem_inter_iff]
      rw [← hy₀_eq, c₁.left_inv hp_c1]
      exact ⟨hp_c1, hp_c2⟩
    · simp only [Set.mem_preimage, h_coe, ψ, writtenInExtChartAt, Function.comp_apply]
      have hleft : (extChartAt (𝓡 2) p).symm y₀ = p :=
        (extChartAt (𝓡 2) p).left_inv (mem_extChartAt_source p)
      rw [hleft]
      exact c₂.map_source hp_c2
  have hp_φ : p ∈ φ.source := by
    simp only [φ, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
      h', OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source]
    refine ⟨⟨hp_c1, ?_⟩, ?_⟩
    · rw [hy₀_eq]; exact ⟨hy₀_h, hy₀_V⟩
    · change h (c₁ p) ∈ c₂.target
      rw [hy₀_eq]; exact hy₀_V.2
  refine ⟨φ, hp_φ, fun q hq => ?_⟩
  simp only [φ, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    h', OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.symm_source] at hq
  have hq_c1 : q ∈ c₁.source := hq.1.1
  have hq_V : c₁ q ∈ V := hq.1.2.2
  have hq_U : c₁.symm (c₁ q) ∈ U_open := hq_V.1.2
  rw [c₁.left_inv hq_c1] at hq_U
  have hq_c2 : Φ q ∈ c₂.source := hq_U.2
  change Φ q = c₂.symm (h' (c₁ q))
  have hh' : h' (c₁ q) = ψ (c₁ q) := by
    change h (c₁ q) = ψ (c₁ q)
    rw [h_coe]
  rw [hh']
  have hψq : ψ (c₁ q) = c₂ (Φ q) := by
    change c₂ (Φ (c₁.symm (c₁ q))) = c₂ (Φ q)
    rw [c₁.left_inv hq_c1]
  rw [hψq, c₂.left_inv hq_c2]

private lemma det_eq_zero_of_mem_interior
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {F_B N_B : S2 → E3}
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B)
    (hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (hWeing : ∀ (p : S2) (v : TangentSpace (𝓡 2) p),
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p (B p v))
    (hDense : Dense {v : S2 | ∃ p : S2,
      N_B p = (v : E3) ∧
      (∀ q : S2, N_B q = (v : E3) → q = p) ∧
      (∀ q : S2, q ≠ p → inner ℝ (F_B q) (v : E3) < inner ℝ (F_B p) (v : E3))})
    (p₀ : S2)
    (hp₀_int : F_B p₀ ∈ interior (closedConvexHull ℝ (Set.range F_B))) :
    (endomInChart B p₀ (extChartAt (𝓡 2) p₀ p₀)).det = 0 := by
  by_contra hdet_ne
  let K_B : Set E3 := closedConvexHull ℝ (Set.range F_B)
  have hN_sphere : ∀ p : S2, N_B p ∈ Metric.sphere (0 : E3) 1 := fun p => by
    rw [Metric.mem_sphere, dist_zero_right]; exact (hN_unit p).1
  let N_S2 : S2 → S2 := Set.codRestrict N_B (Metric.sphere (0 : E3) 1) hN_sphere
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hN_S2_c1 : ContMDiff (𝓡 2) (𝓡 2) 1 N_S2 :=
    hN_c1.codRestrict_sphere hN_sphere
  -- Show mfderiv N_B p₀ is injective since det(B p₀) ≠ 0 and dF_B p₀ is an isometry
  have hdN_inj : Function.Injective (mfderiv (𝓡 2) 𝓘(ℝ, E3) (fun q => (N_S2 q : E3)) p₀) := by
    have hfun : (fun q => (N_S2 q : E3)) = N_B := rfl
    rw [hfun]
    intro u₁ u₂ h
    have hdiff : mfderiv (𝓡 2) 𝓘(ℝ, E3) N_B p₀ (u₁ - u₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.mpr h
    rw [hWeing p₀] at hdiff
    have hB0 : B p₀ (u₁ - u₂) = 0 := by
      let z : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p₀ (B p₀ (u₁ - u₂))
      have hz : z = 0 := hdiff
      have h1 : inner ℝ z z = inner ℝ (B p₀ (u₁ - u₂)) (B p₀ (u₁ - u₂)) := hF_iso p₀ _ _
      rw [hz, inner_zero_left] at h1
      exact inner_self_eq_zero.mp h1.symm
    -- Relate B p₀ (u₁ - u₂) to endomInChart B p₀ (extChartAt (𝓡 2) p₀ p₀)
    let e := extChartAt (𝓡 2) p₀
    let y₀ : E2 := e p₀
    have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p₀)
    let q : S2 := e.symm y₀
    have hq : q = p₀ := e.left_inv (mem_extChartAt_source p₀)
    let dInv : TangentSpace (𝓡 2) y₀ →L[ℝ] TangentSpace (𝓡 2) q := mfderiv (𝓡 2) (𝓡 2) e.symm y₀
    let dFwd : TangentSpace (𝓡 2) q →L[ℝ] TangentSpace (𝓡 2) (e q) := mfderiv (𝓡 2) (𝓡 2) e q
    have hcomp_id : dInv.comp dFwd = ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) q) := by
      have h1 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p₀) hy₀
      simpa [e, y₀, q, dInv, dFwd, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h1
    let M : Matrix (Fin 2) (Fin 2) ℝ := endomInChart B p₀ y₀
    let T : E2 →L[ℝ] E2 := dFwd.comp ((B q).comp dInv)
    have hT_mulVec : ∀ x : E2, M.mulVec (fun j => x j) = fun k => (T x) k := by
      intro x
      ext k
      have hx_sum : x = x 0 • basisVec2 0 + x 1 • basisVec2 1 := by
        ext i; fin_cases i <;> simp [basisVec2]
      let v0 : E2 := dFwd (B q (dInv (basisVec2 0)))
      let v1 : E2 := dFwd (B q (dInv (basisVec2 1)))
      have hTx : T x = x 0 • v0 + x 1 • v1 := by
        conv_lhs => rw [hx_sum]
        rw [map_add, map_smul, map_smul]
        rfl
      have hLHS : M.mulVec (fun j => x j) k = v0 k * x 0 + v1 k * x 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, M, endomInChart, v0, v1, e, y₀, q, dInv, dFwd]
      have hRHS : (T x) k = x 0 * v0 k + x 1 * v1 k := by
        rw [hTx]
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hLHS, hRHS]
      ring
    let w₀ : E2 := u₁ - u₂
    have hB0_q : ∀ (r : S2), r = p₀ → B r w₀ = 0 := by
      intro r hr
      subst hr
      exact hB0
    let w_q : TangentSpace (𝓡 2) q := w₀
    let x : E2 := dFwd w_q
    have hdInv_x : dInv x = w_q := by
      have h1 := congr_arg (fun L => L w_q) hcomp_id
      exact h1
    have hTx0 : T x = 0 := by
      change dFwd (B q (dInv x)) = 0
      rw [hdInv_x, hB0_q q hq, map_zero]
    have hM_mul : M.mulVec (fun j => x j) = 0 := by
      rw [hT_mulVec x, hTx0]
      rfl
    have hM_inj : Function.Injective M.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet_ne
    have hx0_fun : (fun j => x j) = 0 := hM_inj (by simpa using hM_mul)
    have hx0 : x = 0 := by
      ext j; exact congr_fun hx0_fun j
    have hzero : dInv x = 0 := by
      let xT : TangentSpace (𝓡 2) y₀ := x
      have hx0' : xT = 0 := hx0
      change dInv xT = 0
      rw [hx0']
      exact map_zero dInv
    have hw_q0 : w_q = 0 := hdInv_x.symm.trans hzero
    exact sub_eq_zero.mp hw_q0
  obtain ⟨φ, hp₀_φ, hφ_eq⟩ :=
    exists_openPartialHomeomorph_of_injective_mfderiv_coe hN_S2_c1 p₀ hdN_inj
  let U : Set S2 := φ.source ∩ F_B ⁻¹' interior K_B
  have hU_open : IsOpen U := φ.open_source.inter (isOpen_interior.preimage hF_c1.continuous)
  have hp₀_U : p₀ ∈ U := ⟨hp₀_φ, hp₀_int⟩
  have himg_open : IsOpen (φ '' U) :=
    φ.isOpen_image_of_subset_source hU_open Set.inter_subset_left
  have himg_ne : (φ '' U).Nonempty := ⟨φ p₀, p₀, hp₀_U, rfl⟩
  obtain ⟨v, hv_img, hv_D⟩ := hDense.inter_open_nonempty (φ '' U) himg_open himg_ne
  rcases hv_img with ⟨p, hpU, rfl⟩
  rcases hv_D with ⟨p', hp'_N, hp'_uniq, hp'_max⟩
  have hp_N : N_B p = (φ p : E3) := by
    have heq : N_S2 p = φ p := hφ_eq hpU.1
    exact congr_arg Subtype.val heq
  have hp_eq : p = p' := hp'_uniq p hp_N
  subst hp_eq
  -- Every x ∈ K_B satisfies ⟪x, N_B p⟫ ≤ ⟪F_B p, N_B p⟫
  let H : Set E3 := {x : E3 | inner ℝ x (φ p : E3) ≤ inner ℝ (F_B p) (φ p : E3)}
  have hH_conv : Convex ℝ H := by
    intro x hx y hy a b ha hb hab
    change inner ℝ x (φ p : E3) ≤ inner ℝ (F_B p) (φ p : E3) at hx
    change inner ℝ y (φ p : E3) ≤ inner ℝ (F_B p) (φ p : E3) at hy
    change inner ℝ (a • x + b • y) (φ p : E3) ≤ inner ℝ (F_B p) (φ p : E3)
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    calc a * inner ℝ x (φ p : E3) + b * inner ℝ y (φ p : E3)
        ≤ a * inner ℝ (F_B p) (φ p : E3) + b * inner ℝ (F_B p) (φ p : E3) :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = (a + b) * inner ℝ (F_B p) (φ p : E3) := by ring
      _ = inner ℝ (F_B p) (φ p : E3) := by rw [hab, one_mul]
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_id.inner continuous_const) continuous_const
  have hrange_H : Set.range F_B ⊆ H := by
    rintro _ ⟨q, rfl⟩
    by_cases hqp : q = p
    · subst hqp
      change inner ℝ (F_B q) (φ q : E3) ≤ inner ℝ (F_B q) (φ q : E3)
      exact le_rfl
    · exact (hp'_max q hqp).le
  have hKB_H : K_B ⊆ H := closedConvexHull_min hrange_H hH_conv hH_closed
  -- But F_B p ∈ interior K_B, so F_B p + (ε/2) • (φ p) ∈ K_B violates H
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (F_B p) hpU.2
  have hv_norm : ‖(φ p : E3)‖ = 1 := by
    have h := (φ p).2
    rw [Metric.mem_sphere, dist_zero_right] at h
    exact h
  have hmem : F_B p + (ε / 2) • (φ p : E3) ∈ K_B := by
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv_norm, mul_one,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hle : inner ℝ (F_B p + (ε / 2) • (φ p : E3)) (φ p : E3) ≤ inner ℝ (F_B p) (φ p : E3) :=
    hKB_H hmem
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, hv_norm] at hle
  simp at hle
  linarith

private lemma radial_bijective_on_frontier
    {K : Set E3} {x₀ : E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K) :
    (∀ y ∈ frontier K, y ≠ x₀) ∧
    (∀ y₁ ∈ frontier K, ∀ y₂ ∈ frontier K,
      ‖y₁ - x₀‖⁻¹ • (y₁ - x₀) = ‖y₂ - x₀‖⁻¹ • (y₂ - x₀) → y₁ = y₂) ∧
    (∀ u : S2, ∃ y ∈ frontier K, ‖y - x₀‖⁻¹ • (y - x₀) = (u : E3)) := by
  have hne : ∀ y ∈ frontier K, y ≠ x₀ := by
    intro y hy heq
    rw [heq] at hy
    exact hy.2 hx₀
  refine ⟨hne, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂ heq
    have h1_ne : y₁ - x₀ ≠ 0 := sub_ne_zero.mpr (hne y₁ hy₁)
    have h2_ne : y₂ - x₀ ≠ 0 := sub_ne_zero.mpr (hne y₂ hy₂)
    have h1_pos : 0 < ‖y₁ - x₀‖ := norm_pos_iff.mpr h1_ne
    have h2_pos : 0 < ‖y₂ - x₀‖ := norm_pos_iff.mpr h2_ne
    have hrel : ∀ {a b : E3}, a ∈ frontier K → b ∈ frontier K →
        ‖a - x₀‖ < ‖b - x₀‖ →
        ‖a - x₀‖⁻¹ • (a - x₀) = ‖b - x₀‖⁻¹ • (b - x₀) → False := by
      intro a b ha hb hlt hab
      have ha_pos : 0 < ‖a - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne a ha))
      have hb_pos : 0 < ‖b - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hne b hb))
      let t : ℝ := ‖a - x₀‖ / ‖b - x₀‖
      have ht_pos : 0 < t := div_pos ha_pos hb_pos
      have ht_lt : t < 1 := (div_lt_one hb_pos).mpr hlt
      have ha_seg : a ∈ openSegment ℝ x₀ b := by
        refine ⟨1 - t, t, by linarith, ht_pos, by ring, ?_⟩
        have hdiff : a - x₀ = t • (b - x₀) := by
          have hmul := congr_arg (fun z => ‖a - x₀‖ • z) hab
          simp only [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul] at hmul
          rw [hmul]
          dsimp only [t]
          rw [div_eq_mul_inv]
        calc (1 - t) • x₀ + t • b = x₀ + t • (b - x₀) := by
              rw [sub_smul, one_smul, smul_sub]; abel
          _ = x₀ + (a - x₀) := by rw [← hdiff]
          _ = a := by abel
      have ha_int : a ∈ interior K :=
        hK_conv.openSegment_interior_self_subset_interior hx₀ (hK_comp.isClosed.frontier_subset hb) ha_seg
      exact ha.2 ha_int
    rcases lt_trichotomy ‖y₁ - x₀‖ ‖y₂ - x₀‖ with hlt | heqn | hgt
    · exact False.elim (hrel hy₁ hy₂ hlt heq)
    · have hmul := congr_arg (fun z => ‖y₁ - x₀‖ • z) heq
      simp only [smul_smul, mul_inv_cancel₀ h1_pos.ne', one_smul] at hmul
      rw [heqn, mul_inv_cancel₀ h2_pos.ne', one_smul] at hmul
      exact sub_left_inj.mp hmul
    · exact False.elim (hrel hy₂ hy₁ hgt heq.symm)
  · intro u
    have hu : ‖(u : E3)‖ = 1 := by
      have h := u.2
      rw [Metric.mem_sphere, dist_zero_right] at h
      exact h
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall x₀
    let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ x₀ + t • (u : E3) ∈ K}
    have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hx₀⟩
    have hS_bdd : BddAbove S := by
      refine ⟨R, fun t ht => ?_⟩
      have hmem : x₀ + t • (u : E3) ∈ Metric.closedBall x₀ R := hR ht.2
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
        Real.norm_of_nonneg ht.1] at hmem
      exact hmem
    have hS_closed : IsClosed S :=
      isClosed_Ici.inter (hK_comp.isClosed.preimage
        (continuous_const.add (continuous_id.smul continuous_const)))
    let t₀ : ℝ := sSup S
    have ht₀_mem : t₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
    have ht₀_pos : 0 < t₀ := by
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
      have hmem : ε / 2 ∈ S := by
        refine ⟨by linarith, interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_of_nonneg (by linarith)]
        linarith
      exact lt_of_lt_of_le (by linarith) (le_csSup hS_bdd hmem)
    have hnot_int : x₀ + t₀ • (u : E3) ∉ interior K := by
      intro hint
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (x₀ + t₀ • (u : E3)) hint
      have hmem : t₀ + ε / 2 ∈ S := by
        refine ⟨by linarith [ht₀_mem.1], interior_subset (hball ?_)⟩
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : x₀ + (t₀ + ε / 2) • (u : E3) - (x₀ + t₀ • (u : E3)) = (ε / 2) • (u : E3) := by
          rw [add_smul]; abel
        rw [hsub, norm_smul, hu, mul_one, Real.norm_of_nonneg (by linarith)]
        linarith
      have hle : t₀ + ε / 2 ≤ t₀ := le_csSup hS_bdd hmem
      linarith
    refine ⟨x₀ + t₀ • (u : E3), ⟨subset_closure ht₀_mem.2, hnot_int⟩, ?_⟩
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg ht₀_pos.le,
      smul_smul, inv_mul_cancel₀ ht₀_pos.ne', one_smul]

private lemma bijective_of_isCoveringMap_of_existsUnique_fiber
    {G : S2 → S2} (hcov : IsCoveringMap G)
    {p₀ : S2} (huniq : ∀ q : S2, G q = G p₀ → q = p₀) :
    Function.Bijective G := by
  let A : Set S2 := {y : S2 | ∃! q : S2, G q = y}
  have hclopen : IsClopen A := by
    have hA_open : IsOpen A := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      rcases hcov y with ⟨_, U, hyU, hU, _, H, hH⟩
      refine Filter.mem_of_superset (hU.mem_nhds hyU) fun y' hy' => ?_
      rcases hy with ⟨q₀, hq₀, hq₀_uniq⟩
      have hq₀_mem : q₀ ∈ G ⁻¹' U := by simp [Set.mem_preimage, hq₀, hyU]
      let i₀ : G ⁻¹' {y} := (H ⟨q₀, hq₀_mem⟩).2
      let q' : S2 := (H.symm (⟨y', hy'⟩, i₀)).1
      have hq'_eq : G q' = y' := by
        have h1 := hH (H.symm (⟨y', hy'⟩, i₀))
        rw [H.apply_symm_apply] at h1
        exact h1.symm
      refine ⟨q', hq'_eq, fun r hr => ?_⟩
      have hr_mem : r ∈ G ⁻¹' U := by simp [Set.mem_preimage, hr, hy']
      have hq'_mem : q' ∈ G ⁻¹' U := by simp [Set.mem_preimage, hq'_eq, hy']
      have hfst : (H ⟨r, hr_mem⟩).1 = (H ⟨q', hq'_mem⟩).1 := by
        apply Subtype.ext
        rw [hH, hH, hr, hq'_eq]
      have hsnd : (H ⟨r, hr_mem⟩).2 = (H ⟨q', hq'_mem⟩).2 := by
        apply Subtype.ext
        have h1 : G ((H ⟨r, hr_mem⟩).2 : S2) = y := (H ⟨r, hr_mem⟩).2.2
        have h2 : G ((H ⟨q', hq'_mem⟩).2 : S2) = y := (H ⟨q', hq'_mem⟩).2.2
        rw [hq₀_uniq _ h1, hq₀_uniq _ h2]
      have hpair : H ⟨r, hr_mem⟩ = H ⟨q', hq'_mem⟩ := Prod.ext hfst hsnd
      exact congr_arg Subtype.val (H.injective hpair)
    have hAc_open : IsOpen Aᶜ := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      rcases hcov y with ⟨_, U, hyU, hU, _, H, hH⟩
      refine Filter.mem_of_superset (hU.mem_nhds hyU) fun y' hy' => ?_
      intro hy'A
      apply hy
      rcases hy'A with ⟨q₀, hq₀, hq₀_uniq⟩
      have hq₀_mem : q₀ ∈ G ⁻¹' U := by simp [Set.mem_preimage, hq₀, hy']
      let i₀ : G ⁻¹' {y} := (H ⟨q₀, hq₀_mem⟩).2
      let q : S2 := (H.symm (⟨y, hyU⟩, i₀)).1
      have hq_eq : G q = y := by
        have h1 := hH (H.symm (⟨y, hyU⟩, i₀))
        rw [H.apply_symm_apply] at h1
        exact h1.symm
      refine ⟨q, hq_eq, fun r hr => ?_⟩
      have hr_mem : r ∈ G ⁻¹' U := by simp [Set.mem_preimage, hr, hyU]
      have hq_mem : q ∈ G ⁻¹' U := by simp [Set.mem_preimage, hq_eq, hyU]
      have hfst : (H ⟨r, hr_mem⟩).1 = (H ⟨q, hq_mem⟩).1 := by
        apply Subtype.ext
        rw [hH, hH, hr, hq_eq]
      have hsnd : (H ⟨r, hr_mem⟩).2 = (H ⟨q, hq_mem⟩).2 := by
        let r' : S2 := (H.symm (⟨y', hy'⟩, (H ⟨r, hr_mem⟩).2)).1
        have hr'_eq : G r' = y' := by
          have h1 := hH (H.symm (⟨y', hy'⟩, (H ⟨r, hr_mem⟩).2))
          rw [H.apply_symm_apply] at h1
          exact h1.symm
        let q' : S2 := (H.symm (⟨y', hy'⟩, (H ⟨q, hq_mem⟩).2)).1
        have hq'_eq : G q' = y' := by
          have h1 := hH (H.symm (⟨y', hy'⟩, (H ⟨q, hq_mem⟩).2))
          rw [H.apply_symm_apply] at h1
          exact h1.symm
        have heq_rq : r' = q' := (hq₀_uniq r' hr'_eq).trans (hq₀_uniq q' hq'_eq).symm
        have heq_sub : H.symm (⟨y', hy'⟩, (H ⟨r, hr_mem⟩).2) =
            H.symm (⟨y', hy'⟩, (H ⟨q, hq_mem⟩).2) := Subtype.ext heq_rq
        have h1 := H.symm.injective heq_sub
        exact (Prod.mk.inj h1).2
      have hpair : H ⟨r, hr_mem⟩ = H ⟨q, hq_mem⟩ := Prod.ext hfst hsnd
      exact congr_arg Subtype.val (H.injective hpair)
    exact ⟨isOpen_compl_iff.mp hAc_open, hA_open⟩
  have hA_ne : A.Nonempty := ⟨G p₀, p₀, rfl, huniq⟩
  have hA_univ : A = Set.univ := by
    have : ConnectedSpace S2 := connectedSpace_iff_univ.mpr isConnected_S2_univ
    exact hclopen.eq_univ hA_ne
  refine ⟨fun q₁ q₂ h => ?_, fun y => ?_⟩
  · have hy : G q₂ ∈ A := by rw [hA_univ]; trivial
    rcases hy with ⟨q, -, hq⟩
    exact (hq q₁ h).trans (hq q₂ rfl).symm
  · have hy : y ∈ A := by rw [hA_univ]; trivial
    rcases hy with ⟨q, hq, -⟩
    exact ⟨q, hq⟩

private lemma inner_sub_interior_ne_zero_of_frontier
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {K : Set E3} {F_B N_B : S2 → E3} {x₀ : E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K)
    (hF_sub : ∀ p : S2, F_B p ∈ frontier K)
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0)
    (p : S2) :
    inner ℝ (F_B p - x₀) (N_B p) ≠ 0 := by
  have hFp_not_int : F_B p ∉ interior K := (hF_sub p).2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hK_conv.interior isOpen_interior hFp_not_int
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
  have hw_norm : ‖w‖ = 1 := by
    dsimp only [w]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)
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
        hK_comp.isClosed.frontier_subset (hF_sub (e.symm (γ t)))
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

private lemma radial_map_isLocalHomeomorph
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {K : Set E3} {F_B N_B : S2 → E3} {x₀ : E3}
    (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) (hx₀ : x₀ ∈ interior K)
    (hF_sub : ∀ p : S2, F_B p ∈ frontier K)
    (hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B)
    (hF_iso : ∀ (p : S2) (u v : TangentSpace (𝓡 2) p),
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = inner ℝ u v)
    (hN_unit : ∀ p : S2, ‖N_B p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p,
        inner ℝ (N_B p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v) = 0) :
    let gE : S2 → E3 := fun p => ‖F_B p - x₀‖⁻¹ • (F_B p - x₀)
    have hgE_sphere : ∀ p : S2, gE p ∈ Metric.sphere (0 : E3) 1 := fun p => by
      have hne : F_B p - x₀ ≠ 0 := sub_ne_zero.mpr (fun h => by
        have := hF_sub p; rw [h] at this; exact this.2 hx₀)
      rw [Metric.mem_sphere, dist_zero_right]
      dsimp only [gE]
      rw [norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
    IsLocalHomeomorph (Set.codRestrict gE (Metric.sphere (0 : E3) 1) hgE_sphere) := by
  intro gE hgE_sphere
  let G : S2 → S2 := Set.codRestrict gE (Metric.sphere (0 : E3) 1) hgE_sphere
  let ρ : E3 → E3 := fun y => ‖y - x₀‖⁻¹ • (y - x₀)
  have hρ_c1 : ∀ y : E3, y ≠ x₀ → ContDiffAt ℝ 1 ρ y := by
    intro y hy
    have hsub_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr hy
    have hsub : ContDiffAt ℝ 1 (fun z : E3 => z - x₀) y :=
      contDiffAt_id.sub contDiffAt_const
    have hnorm : ContDiffAt ℝ 1 (fun z : E3 => ‖z - x₀‖) y := hsub.norm ℝ hsub_ne
    have hinv : ContDiffAt ℝ 1 (fun z : E3 => ‖z - x₀‖⁻¹) y :=
      hnorm.inv (norm_ne_zero_iff.mpr hsub_ne)
    exact hinv.smul hsub
  have hgE_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 gE := by
    intro p
    have hne : F_B p ≠ x₀ := fun h => by
      have := hF_sub p; rw [h] at this; exact this.2 hx₀
    have h1 : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, E3) 1 ρ (F_B p) :=
      contMDiffAt_iff_contDiffAt.mpr (hρ_c1 (F_B p) hne)
    exact h1.comp p (hF_c1 p)
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  have hG_c1 : ContMDiff (𝓡 2) (𝓡 2) 1 G := hgE_c1.codRestrict_sphere hgE_sphere
  apply IsLocalHomeomorph.mk
  intro p
  refine exists_openPartialHomeomorph_of_injective_mfderiv_coe hG_c1 p ?_
  have hfun : (fun q => (G q : E3)) = gE := rfl
  rw [hfun]
  intro u₁ u₂ h
  have hdiff : mfderiv (𝓡 2) 𝓘(ℝ, E3) gE p (u₁ - u₂) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr h
  -- Compute mfderiv gE p v via fderiv of ρ at F_B p
  let v : TangentSpace (𝓡 2) p := u₁ - u₂
  let r : E3 := F_B p - x₀
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr (fun h0 => by
    have := hF_sub p; rw [h0] at this; exact this.2 hx₀)
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
  let w : E3 := mfderiv (𝓡 2) 𝓘(ℝ, E3) F_B p v
  -- Differentiate t ↦ ρ (F_B (e.symm (y₀ + t • v))) = ‖f t‖⁻¹ • f t at t = 0
  let e := extChartAt (𝓡 2) p
  let y₀ : E2 := e p
  have hy₀ : y₀ ∈ e.target := e.map_source (mem_extChartAt_source p)
  have hsymm_y₀ : e.symm y₀ = p := e.left_inv (mem_extChartAt_source p)
  let u : E2 := v
  let γ : ℝ → E2 := fun t => y₀ + t • u
  let f : ℝ → E3 := fun t => (F_B ∘ e.symm) (γ t) - x₀
  have hγ0 : γ 0 = y₀ := by simp [γ]
  have hf0 : f 0 = r := by simp [f, γ, hsymm_y₀, r]
  have hγ_d : HasDerivAt γ u 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add y₀
    rwa [one_smul] at h1
  have hF_diff : DifferentiableAt ℝ (F_B ∘ e.symm) y₀ :=
    (contDiffAt_comp_extChartAt_symm_E3 hF_c1 p hy₀).differentiableAt (by simp)
  have hf_d : HasDerivAt f w 0 := by
    have hFd : HasFDerivAt (F_B ∘ e.symm) (fderiv ℝ (F_B ∘ e.symm) y₀) (γ 0) := by
      rw [hγ0]; exact hF_diff.hasFDerivAt
    have h1 := (hFd.comp_hasDerivAt 0 hγ_d).sub_const x₀
    rwa [fderiv_comp_extChartAt_symm_self_E3 hF_c1 p v] at h1
  have hgE_diff : DifferentiableAt ℝ (gE ∘ e.symm) y₀ :=
    (contDiffAt_comp_extChartAt_symm_E3 hgE_c1 p hy₀).differentiableAt (by simp)
  have hg_d1 : HasDerivAt (fun t => ‖f t‖⁻¹ • f t) 0 0 := by
    have hGd : HasFDerivAt (gE ∘ e.symm) (fderiv ℝ (gE ∘ e.symm) y₀) (γ 0) := by
      rw [hγ0]; exact hgE_diff.hasFDerivAt
    have h1 := hGd.comp_hasDerivAt 0 hγ_d
    rw [fderiv_comp_extChartAt_symm_self_E3 hgE_c1 p v] at h1
    have hdiff' : mfderiv (𝓡 2) 𝓘(ℝ, E3) gE p v = 0 := hdiff
    rw [hdiff'] at h1
    exact h1
  have hnorm_d : HasDerivAt (fun t => ‖f t‖) (inner ℝ (f 0) w / ‖f 0‖) 0 := by
    have hsq : HasDerivAt (fun t => ‖f t‖ ^ 2) (2 * inner ℝ (f 0) w) 0 := hf_d.norm_sq
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (‖f 0‖ ^ 2))) (‖f 0‖ ^ 2) :=
      Real.hasDerivAt_sqrt (by rw [hf0]; exact (sq_pos_of_pos hr_pos).ne')
    have hcomp := hsqrt.comp 0 hsq
    have heq_fn : (Real.sqrt ∘ fun t => ‖f t‖ ^ 2) = fun t => ‖f t‖ := by
      funext t; exact Real.sqrt_sq (norm_nonneg _)
    rw [heq_fn, Real.sqrt_sq (norm_nonneg _)] at hcomp
    have hval : (1 / (2 * ‖f 0‖)) * (2 * inner ℝ (f 0) w) = inner ℝ (f 0) w / ‖f 0‖ := by
      rw [hf0]; field_simp [hr_pos.ne']
    rwa [hval] at hcomp
  have hinv_d : HasDerivAt (fun t => ‖f t‖⁻¹) (-(inner ℝ (f 0) w / ‖f 0‖) / ‖f 0‖ ^ 2) 0 :=
    hnorm_d.inv (by rw [hf0]; exact hr_pos.ne')
  have hg_d2 : HasDerivAt (fun t => ‖f t‖⁻¹ • f t)
      (‖f 0‖⁻¹ • w + (-(inner ℝ (f 0) w / ‖f 0‖) / ‖f 0‖ ^ 2) • f 0) 0 :=
    hinv_d.smul hf_d
  have hcomb0 : ‖r‖⁻¹ • w + (-(inner ℝ r w / ‖r‖) / ‖r‖ ^ 2) • r = 0 := by
    have := hg_d2.unique hg_d1
    rwa [hf0] at this
  -- Take inner product with N_B p: ⟪w, N_B p⟫ = 0, ⟪r, N_B p⟫ ≠ 0 => coefficient of r is 0 => w = 0
  have hw_orth : inner ℝ w (N_B p) = 0 := by
    rw [real_inner_comm]; exact (hN_unit p).2 v
  have hr_ne_orth : inner ℝ r (N_B p) ≠ 0 :=
    inner_sub_interior_ne_zero_of_frontier hK_comp hK_conv hx₀ hF_sub hF_c1 hF_iso hN_unit p
  have hdot := congr_arg (fun z => inner ℝ z (N_B p)) hcomb0
  rw [inner_add_left, inner_smul_left, inner_smul_left, inner_zero_left, hw_orth] at hdot
  simp only [conj_trivial, mul_zero, zero_add, mul_eq_zero] at hdot
  have hcoeff0 : -(inner ℝ r w / ‖r‖) / ‖r‖ ^ 2 = 0 := hdot.resolve_right hr_ne_orth
  rw [hcoeff0, zero_smul, add_zero, smul_eq_zero] at hcomb0
  have hw0 : w = 0 := hcomb0.resolve_left (inv_ne_zero hr_pos.ne')
  have hnorm_v : inner ℝ v v = 0 := by
    have h1 : inner ℝ w w = inner ℝ v v := hF_iso p v v
    rw [hw0, inner_zero_left] at h1
    exact h1.symm
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hnorm_v)

end Helpers

theorem main : H1 → H2 → OMA.R_mo_283568_R1_H2_R1.H2 := by
  intro hH1 hH2 _ _ K F _ B F_B N_B hB hF_c3 hN_c2 hF_iso hN_unit hWeing
  have hF_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 F_B := hF_c3.of_le (by norm_num)
  have hN_c1 : ContMDiff (𝓡 2) 𝓘(ℝ, E3) 1 N_B := hN_c2.of_le (by norm_num)
  let K_B : Set E3 := closedConvexHull ℝ (Set.range F_B)
  have hK_comp : IsCompact K_B := isCompact_closedConvexHull_range hF_c1.continuous
  have hK_conv : Convex ℝ K_B := convex_closedConvexHull
  have hK_int : (interior K_B).Nonempty := nonempty_interior_closedConvexHull_range hF_c1 hF_iso
  have hDense := hH1 B F_B N_B hB hF_c3 hN_c2 hF_iso hN_unit hWeing
  have hdet0 : ∀ p : S2, F_B p ∈ interior K_B →
      (endomInChart B p (extChartAt (𝓡 2) p p)).det = 0 :=
    fun p hp => det_eq_zero_of_mem_interior hF_c1 hN_c1 hF_iso hN_unit hWeing hDense p hp
  have hF_sub : ∀ p : S2, F_B p ∈ frontier K_B :=
    hH2 B F_B N_B hB hF_c3 hN_c2 hF_iso hN_unit hWeing hK_int hdet0
  obtain ⟨x₀, hx₀⟩ := hK_int
  obtain ⟨hfr_ne, hrad_inj, hrad_surj⟩ := radial_bijective_on_frontier hK_comp hK_conv hx₀
  let gE : S2 → E3 := fun p => ‖F_B p - x₀‖⁻¹ • (F_B p - x₀)
  have hgE_sphere : ∀ p : S2, gE p ∈ Metric.sphere (0 : E3) 1 := fun p => by
    have hne : F_B p - x₀ ≠ 0 := sub_ne_zero.mpr (hfr_ne (F_B p) (hF_sub p))
    rw [Metric.mem_sphere, dist_zero_right]
    dsimp only [gE]
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)
  let G : S2 → S2 := Set.codRestrict gE (Metric.sphere (0 : E3) 1) hgE_sphere
  have hG_loc : IsLocalHomeomorph G :=
    radial_map_isLocalHomeomorph hK_comp hK_conv hx₀ hF_sub hF_c1 hF_iso hN_unit
  have hG_cov : IsCoveringMap G := isLocalHomeomorph_iff_isCoveringMap.mp hG_loc
  -- Pick one singleton fiber of G from the dense set hDense
  have hS2_ne : (Set.univ : Set S2).Nonempty := isConnected_S2_univ.nonempty
  obtain ⟨v₀, -, p₀, -, -, hp₀_max⟩ := hDense.inter_open_nonempty Set.univ isOpen_univ hS2_ne
  have hG_uniq : ∀ q : S2, G q = G p₀ → q = p₀ := by
    intro q hq
    have hgq : gE q = gE p₀ := congr_arg Subtype.val hq
    have hFq : F_B q = F_B p₀ := hrad_inj (F_B q) (hF_sub q) (F_B p₀) (hF_sub p₀) hgq
    by_contra hne
    have hlt := hp₀_max q hne
    rw [hFq] at hlt
    exact lt_irrefl _ hlt
  have hG_bij : Function.Bijective G :=
    bijective_of_isCoveringMap_of_existsUnique_fiber hG_cov hG_uniq
  refine ⟨K_B, hK_comp, hK_conv, ⟨x₀, hx₀⟩, ?_, ?_⟩
  · intro q₁ q₂ h
    apply hG_bij.1
    apply Subtype.ext
    change gE q₁ = gE q₂
    simp [gE, h]
  · apply Set.Subset.antisymm
    · rintro _ ⟨p, rfl⟩; exact hF_sub p
    · intro y hy
      have hy_ne : y - x₀ ≠ 0 := sub_ne_zero.mpr (hfr_ne y hy)
      let u : S2 := ⟨‖y - x₀‖⁻¹ • (y - x₀), by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)⟩
      obtain ⟨p, hp⟩ := hG_bij.2 u
      have hgp : gE p = (u : E3) := congr_arg Subtype.val hp
      exact ⟨p, hrad_inj (F_B p) (hF_sub p) y hy hgp⟩

end OMA.R_mo_283568_R1_H2_R1_H2_R1

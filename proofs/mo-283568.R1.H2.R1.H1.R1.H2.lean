import OMAReductions.R_mo_283568_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Proof of `mo-283568.R1.H2.R1.H1.R1.H2` (Bonnet uniqueness on an open connected subset `U ⊆ S²`).

On any chart ball `Ω ⊆ e.symm ⁻¹' U`, let `M₁(y), M₂(y) : Matrix (Fin 3) (Fin 3) ℝ` be the
invertible `3 × 3` frame matrices `[∂₀f_m(y), ∂₁f_m(y), n_m(y)]`, and define `R(y) = M₂(y) * M₁(y)⁻¹`.
Differentiating `R M₁ = M₂` and multiplying on the left by `M₂ᵀ` gives
`M₂ᵀ (∂_i R) M₁ = M₂ᵀ (∂_i M₂) - M₁ᵀ (∂_i M₁) = 0` (by Schwarz + Koszul + Weingarten + `‖n_m‖ = 1`),
so `∂_i R = 0`, hence `R = 1`, `M₂ = M₁`, and `f₂ = f₁` on `Ω`. Connectedness of `U` propagates
agreement from `q₀` to all of `U`.
-/

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H2

open OMA.S_mo_283568 OMA.R_mo_283568_R1 OMA.R_mo_283568_R1_H2_R1 OMA.R_mo_283568_R1_H2_R1_H1_R1
open Bundle Filter Topology
open scoped Bundle ContDiff Manifold

private lemma extChartAt_target_S2 (p₀ : S2) :
    (extChartAt (𝓡 2) p₀).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p₀)

private lemma e2_decomp (w : E2) : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := by
  ext i
  fin_cases i <;> simp [basisVec2]

private lemma sum_mul_eq_inner (u v : E3) :
    (∑ x : Fin 3, u x * v x) = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [star_trivial]
  ring

private lemma fderiv_comp_extChartAt_symm_on
    {G : S2 → E3} {U : Set S2} (hU : IsOpen U) (hG : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 G U)
    (p₀ : S2) {y : E2} (hyU : (extChartAt (𝓡 2) p₀).symm y ∈ U) (u : E2) :
    fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) y u =
      mfderiv (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y)
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm y u) := by
  have hy : y ∈ (extChartAt (𝓡 2) p₀).target := by rw [extChartAt_target_S2]; trivial
  have hG_diff : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G ((extChartAt (𝓡 2) p₀).symm y) :=
    ((hG _ hyU).contMDiffAt (hU.mem_nhds hyU)).mdifferentiableAt (by simp)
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

private lemma contDiffAt_comp_extChartAt_symm_on
    {G : S2 → E3} {U : Set S2} {m : ℕ∞} (hU : IsOpen U)
    (hG : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) m G U) (p₀ : S2)
    {y : E2} (hyU : (extChartAt (𝓡 2) p₀).symm y ∈ U) :
    ContDiffAt ℝ m (G ∘ (extChartAt (𝓡 2) p₀).symm) y := by
  have hy : y ∈ (extChartAt (𝓡 2) p₀).target := by rw [extChartAt_target_S2]; trivial
  have hsymm_at : ContMDiffAt (𝓡 2) (𝓡 2) m (extChartAt (𝓡 2) p₀).symm y :=
    (contMDiffOn_extChartAt_symm p₀ y hy).contMDiffAt ((isOpen_extChartAt_target p₀).mem_nhds hy)
  have hG_at : ContMDiffAt (𝓡 2) 𝓘(ℝ, E3) m G ((extChartAt (𝓡 2) p₀).symm y) :=
    (hG _ hyU).contMDiffAt (hU.mem_nhds hyU)
  exact contMDiffAt_iff_contDiffAt.mp (hG_at.comp y hsymm_at)

private lemma fderiv_inner_apply {a b : E2 → E3} {y : E2}
    (ha : DifferentiableAt ℝ a y) (hb : DifferentiableAt ℝ b y) (v : E2) :
    fderiv ℝ (fun z => inner ℝ (a z) (b z)) y v =
      inner ℝ (a y) (fderiv ℝ b y v) + inner ℝ (fderiv ℝ a y v) (b y) := by
  let γ : ℝ → E2 := fun t => y + t • v
  have hγ0 : γ 0 = y := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    rwa [one_smul] at h
  have ha1 : HasDerivAt (a ∘ γ) (fderiv ℝ a y v) 0 :=
    (by rw [hγ0]; exact ha.hasFDerivAt : HasFDerivAt a _ (γ 0)).comp_hasDerivAt 0 hγ
  have hb1 : HasDerivAt (b ∘ γ) (fderiv ℝ b y v) 0 :=
    (by rw [hγ0]; exact hb.hasFDerivAt : HasFDerivAt b _ (γ 0)).comp_hasDerivAt 0 hγ
  have hab : DifferentiableAt ℝ (fun z => inner ℝ (a z) (b z)) y := ha.inner ℝ hb
  have h1 : HasDerivAt ((fun z => inner ℝ (a z) (b z)) ∘ γ)
      (fderiv ℝ (fun z => inner ℝ (a z) (b z)) y v) 0 :=
    (by rw [hγ0]; exact hab.hasFDerivAt : HasFDerivAt (fun z => inner ℝ (a z) (b z)) _ (γ 0)).comp_hasDerivAt 0 hγ
  have h2 := ha1.inner ℝ hb1
  simpa [Function.comp_apply, hγ0] using h1.unique h2

private lemma fderiv_clm_apply_const {f : E2 → E3} {y : E2}
    (hf : ContDiffAt ℝ 2 f y) (v w : E2) :
    fderiv ℝ (fun z => fderiv ℝ f z w) y v = fderiv ℝ (fderiv ℝ f) y v w := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun z => fderiv ℝ f z w)
      ((ContinuousLinearMap.apply ℝ E3 w).comp (fderiv ℝ (fderiv ℝ f) y)) y :=
    (ContinuousLinearMap.apply ℝ E3 w).hasFDerivAt.comp y hdiff.hasFDerivAt
  exact congr_arg (fun T => T v) h1.fderiv

private lemma fderiv_symm_of_contDiffAt_two {f : E2 → E3} {y : E2}
    (hf : ContDiffAt ℝ 2 f y) (i j : Fin 2) :
    fderiv ℝ (fun z => fderiv ℝ f z (basisVec2 j)) y (basisVec2 i) =
      fderiv ℝ (fun z => fderiv ℝ f z (basisVec2 i)) y (basisVec2 j) := by
  rw [fderiv_clm_apply_const hf, fderiv_clm_apply_const hf]
  have hsymm : IsSymmSndFDerivAt ℝ f y := hf.isSymmSndFDerivAt (by simp)
  exact hsymm.eq (basisVec2 i) (basisVec2 j)

private lemma fderiv_coord_apply {v : E2 → E3} {y : E2}
    (hv : DifferentiableAt ℝ v y) (r : Fin 3) (u : E2) :
    fderiv ℝ (fun z => v z r) y u = (fderiv ℝ v y u) r := by
  have h1 : HasFDerivAt ((EuclideanSpace.proj r : E3 → ℝ) ∘ v)
      ((EuclideanSpace.proj r).comp (fderiv ℝ v y)) y :=
    (EuclideanSpace.proj r).hasFDerivAt.comp y hv.hasFDerivAt
  exact congr_arg (fun T => T u) h1.fderiv

private lemma fderiv_finset_sum_mul {α β : Fin 3 → E2 → ℝ} {y : E2}
    (hα : ∀ k : Fin 3, DifferentiableAt ℝ (α k) y)
    (hβ : ∀ k : Fin 3, DifferentiableAt ℝ (β k) y) (u : E2) :
    fderiv ℝ (fun z => ∑ k : Fin 3, α k z * β k z) y u =
      ∑ k : Fin 3, (fderiv ℝ (α k) y u * β k y + α k y * fderiv ℝ (β k) y u) := by
  have hterm : ∀ k : Fin 3, HasFDerivAt (fun z => α k z * β k z)
      (α k y • fderiv ℝ (β k) y + β k y • fderiv ℝ (α k) y) y :=
    fun k => (hα k).hasFDerivAt.fun_mul (hβ k).hasFDerivAt
  have hsum : HasFDerivAt (fun z => ∑ k : Fin 3, α k z * β k z)
      (∑ k : Fin 3, (α k y • fderiv ℝ (β k) y + β k y • fderiv ℝ (α k) y)) y :=
    HasFDerivAt.fun_sum fun k _ => hterm k
  rw [hsum.fderiv]
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.coe_add',
    Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma differentiableAt_matrix_det {M : E2 → Matrix (Fin 3) (Fin 3) ℝ} {y : E2}
    (hM : ∀ r c : Fin 3, DifferentiableAt ℝ (fun z => M z r c) y) :
    DifferentiableAt ℝ (fun z => (M z).det) y := by
  have h : (fun z => (M z).det) = fun z =>
      M z 0 0 * M z 1 1 * M z 2 2 - M z 0 0 * M z 1 2 * M z 2 1 - M z 0 1 * M z 1 0 * M z 2 2 +
      M z 0 1 * M z 1 2 * M z 2 0 + M z 0 2 * M z 1 0 * M z 2 1 - M z 0 2 * M z 1 1 * M z 2 0 := by
    funext z; exact Matrix.det_fin_three (M z)
  rw [h]
  exact ((((((hM 0 0).mul (hM 1 1)).mul (hM 2 2)).sub
    (((hM 0 0).mul (hM 1 2)).mul (hM 2 1))).sub
    (((hM 0 1).mul (hM 1 0)).mul (hM 2 2))).add
    (((hM 0 1).mul (hM 1 2)).mul (hM 2 0))).add
    (((hM 0 2).mul (hM 1 0)).mul (hM 2 1)) |>.sub
    (((hM 0 2).mul (hM 1 1)).mul (hM 2 0))

private lemma differentiableAt_matrix_adjugate {M : E2 → Matrix (Fin 3) (Fin 3) ℝ} {y : E2}
    (hM : ∀ r c : Fin 3, DifferentiableAt ℝ (fun z => M z r c) y) (r c : Fin 3) :
    DifferentiableAt ℝ (fun z => Matrix.adjugate (M z) r c) y := by
  let N : E2 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun z => Matrix.updateRow (M z) c (Pi.single r (1 : ℝ))
  have hEq : (fun z => Matrix.adjugate (M z) r c) = fun z => (N z).det := by
    funext z
    exact Matrix.adjugate_apply (M z) r c
  rw [hEq]
  refine differentiableAt_matrix_det fun i j => ?_
  by_cases hic : i = c
  · subst hic
    have hconst : (fun z : E2 => N z i j) = fun _ : E2 => (Pi.single r (1 : ℝ) : Fin 3 → ℝ) j := by
      funext z; simp [N]
    rw [hconst]
    exact differentiableAt_const _
  · have hne : (fun z : E2 => N z i j) = fun z => M z i j := by
      funext z; simp [N, hic]
    rw [hne]
    exact hM i j

private lemma differentiableAt_matrix_inv {M : E2 → Matrix (Fin 3) (Fin 3) ℝ} {y : E2}
    (hM : ∀ r c : Fin 3, DifferentiableAt ℝ (fun z => M z r c) y)
    (hdet : (M y).det ≠ 0) (r c : Fin 3) :
    DifferentiableAt ℝ (fun z => (M z)⁻¹ r c) y := by
  have h : (fun z => (M z)⁻¹ r c) = fun z => ((M z).det)⁻¹ * Matrix.adjugate (M z) r c := by
    funext z
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [h]
  exact ((differentiableAt_matrix_det hM).inv hdet).mul (differentiableAt_matrix_adjugate hM r c)

/-- Pure Euclidean moving-frame uniqueness on an open preconnected set `Ω ⊆ E2`. -/
private lemma euclidean_frame_uniqueness
    {Ω : Set E2} (hΩ_open : IsOpen Ω) (hΩ_preconn : IsPreconnected Ω)
    {y₀ : E2} (hy₀ : y₀ ∈ Ω)
    {f₁ n₁ f₂ n₂ : E2 → E3}
    {Bmat : E2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hf₁_c2 : ∀ y ∈ Ω, ContDiffAt ℝ 2 f₁ y)
    (hf₂_c2 : ∀ y ∈ Ω, ContDiffAt ℝ 2 f₂ y)
    (hn₁_c1 : ∀ y ∈ Ω, ContDiffAt ℝ 1 n₁ y)
    (hn₂_c1 : ∀ y ∈ Ω, ContDiffAt ℝ 1 n₂ y)
    (he_inner : ∀ y ∈ Ω, ∀ a b : Fin 2,
      inner ℝ (fderiv ℝ f₁ y (basisVec2 a)) (fderiv ℝ f₁ y (basisVec2 b)) =
        inner ℝ (fderiv ℝ f₂ y (basisVec2 a)) (fderiv ℝ f₂ y (basisVec2 b)))
    (hn₁_orth : ∀ y ∈ Ω, ∀ j : Fin 2, inner ℝ (n₁ y) (fderiv ℝ f₁ y (basisVec2 j)) = 0)
    (hn₂_orth : ∀ y ∈ Ω, ∀ j : Fin 2, inner ℝ (n₂ y) (fderiv ℝ f₂ y (basisVec2 j)) = 0)
    (hn₁_sq : ∀ y ∈ Ω, inner ℝ (n₁ y) (n₁ y) = 1)
    (hn₂_sq : ∀ y ∈ Ω, inner ℝ (n₂ y) (n₂ y) = 1)
    (hWeing₁ : ∀ y ∈ Ω, ∀ i : Fin 2,
      fderiv ℝ n₁ y (basisVec2 i) =
        Bmat y 0 i • fderiv ℝ f₁ y (basisVec2 0) + Bmat y 1 i • fderiv ℝ f₁ y (basisVec2 1))
    (hWeing₂ : ∀ y ∈ Ω, ∀ i : Fin 2,
      fderiv ℝ n₂ y (basisVec2 i) =
        Bmat y 0 i • fderiv ℝ f₂ y (basisVec2 0) + Bmat y 1 i • fderiv ℝ f₂ y (basisVec2 1))
    (hdet₁ : ∀ y ∈ Ω,
      (Matrix.of fun row (c : Fin 3) =>
        (![fderiv ℝ f₁ y (basisVec2 0), fderiv ℝ f₁ y (basisVec2 1), n₁ y] c) row).det ≠ 0)
    (hdet₂ : ∀ y ∈ Ω,
      (Matrix.of fun row (c : Fin 3) =>
        (![fderiv ℝ f₂ y (basisVec2 0), fderiv ℝ f₂ y (basisVec2 1), n₂ y] c) row).det ≠ 0)
    (hf_y₀ : f₁ y₀ = f₂ y₀)
    (he_y₀ : ∀ j : Fin 2, fderiv ℝ f₁ y₀ (basisVec2 j) = fderiv ℝ f₂ y₀ (basisVec2 j))
    (hn_y₀ : n₁ y₀ = n₂ y₀) :
    ∀ y ∈ Ω, f₁ y = f₂ y ∧
      (∀ j : Fin 2, fderiv ℝ f₁ y (basisVec2 j) = fderiv ℝ f₂ y (basisVec2 j)) ∧
      n₁ y = n₂ y := by
  let e₁ : Fin 2 → E2 → E3 := fun j y => fderiv ℝ f₁ y (basisVec2 j)
  let e₂ : Fin 2 → E2 → E3 := fun j y => fderiv ℝ f₂ y (basisVec2 j)
  let col₁ : Fin 3 → E2 → E3 := ![e₁ 0, e₁ 1, n₁]
  let col₂ : Fin 3 → E2 → E3 := ![e₂ 0, e₂ 1, n₂]
  let M₁ : E2 → Matrix (Fin 3) (Fin 3) ℝ := fun y => Matrix.of fun row c => (col₁ c y) row
  let M₂ : E2 → Matrix (Fin 3) (Fin 3) ℝ := fun y => Matrix.of fun row c => (col₂ c y) row
  let R : E2 → Matrix (Fin 3) (Fin 3) ℝ := fun y => M₂ y * (M₁ y)⁻¹
  have he₁_diff : ∀ y ∈ Ω, ∀ j : Fin 2, DifferentiableAt ℝ (e₁ j) y := fun y hy j =>
    ((hf₁_c2 y hy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const |>.differentiableAt (by simp)
  have he₂_diff : ∀ y ∈ Ω, ∀ j : Fin 2, DifferentiableAt ℝ (e₂ j) y := fun y hy j =>
    ((hf₂_c2 y hy).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const |>.differentiableAt (by simp)
  have hn₁_diff : ∀ y ∈ Ω, DifferentiableAt ℝ n₁ y := fun y hy =>
    (hn₁_c1 y hy).differentiableAt (by simp)
  have hn₂_diff : ∀ y ∈ Ω, DifferentiableAt ℝ n₂ y := fun y hy =>
    (hn₂_c1 y hy).differentiableAt (by simp)
  have hcol₁_diff : ∀ y ∈ Ω, ∀ c : Fin 3, DifferentiableAt ℝ (col₁ c) y := by
    intro y hy c; match c with
    | 0 => exact he₁_diff y hy 0
    | 1 => exact he₁_diff y hy 1
    | 2 => exact hn₁_diff y hy
  have hcol₂_diff : ∀ y ∈ Ω, ∀ c : Fin 3, DifferentiableAt ℝ (col₂ c) y := by
    intro y hy c; match c with
    | 0 => exact he₂_diff y hy 0
    | 1 => exact he₂_diff y hy 1
    | 2 => exact hn₂_diff y hy
  have hM₁_diff : ∀ y ∈ Ω, ∀ row c : Fin 3, DifferentiableAt ℝ (fun z => M₁ z row c) y := by
    intro y hy row c
    change DifferentiableAt ℝ ((EuclideanSpace.proj row) ∘ col₁ c) y
    exact (EuclideanSpace.proj row).differentiableAt.comp y (hcol₁_diff y hy c)
  have hM₂_diff : ∀ y ∈ Ω, ∀ row c : Fin 3, DifferentiableAt ℝ (fun z => M₂ z row c) y := by
    intro y hy row c
    change DifferentiableAt ℝ ((EuclideanSpace.proj row) ∘ col₂ c) y
    exact (EuclideanSpace.proj row).differentiableAt.comp y (hcol₂_diff y hy c)
  have hcol_inner : ∀ y ∈ Ω, ∀ a b : Fin 3,
      inner ℝ (col₁ a y) (col₁ b y) = inner ℝ (col₂ a y) (col₂ b y) := by
    intro y hy a b
    match a, b with
    | 0, 0 => exact he_inner y hy 0 0
    | 0, 1 => exact he_inner y hy 0 1
    | 0, 2 =>
      change inner ℝ (e₁ 0 y) (n₁ y) = inner ℝ (e₂ 0 y) (n₂ y)
      rw [real_inner_comm (n₁ y), real_inner_comm (n₂ y)]
      exact (hn₁_orth y hy 0).trans (hn₂_orth y hy 0).symm
    | 1, 0 => exact he_inner y hy 1 0
    | 1, 1 => exact he_inner y hy 1 1
    | 1, 2 =>
      change inner ℝ (e₁ 1 y) (n₁ y) = inner ℝ (e₂ 1 y) (n₂ y)
      rw [real_inner_comm (n₁ y), real_inner_comm (n₂ y)]
      exact (hn₁_orth y hy 1).trans (hn₂_orth y hy 1).symm
    | 2, 0 => exact (hn₁_orth y hy 0).trans (hn₂_orth y hy 0).symm
    | 2, 1 => exact (hn₁_orth y hy 1).trans (hn₂_orth y hy 1).symm
    | 2, 2 => exact (hn₁_sq y hy).trans (hn₂_sq y hy).symm
  have hGram : ∀ y ∈ Ω, (M₁ y).transpose * M₁ y = (M₂ y).transpose * M₂ y := by
    intro y hy
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M₁, M₂, Matrix.of_apply]
    rw [sum_mul_eq_inner (col₁ a y) (col₁ b y), sum_mul_eq_inner (col₂ a y) (col₂ b y)]
    exact hcol_inner y hy a b
  have hdet_M₁ : ∀ y ∈ Ω, (M₁ y).det ≠ 0 := by
    intro y hy
    have hEq : M₁ y = Matrix.of fun row (c : Fin 3) =>
        (![fderiv ℝ f₁ y (basisVec2 0), fderiv ℝ f₁ y (basisVec2 1), n₁ y] c) row := by
      ext row c; match c with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hEq]; exact hdet₁ y hy
  have hdet_M₂ : ∀ y ∈ Ω, (M₂ y).det ≠ 0 := by
    intro y hy
    have hEq : M₂ y = Matrix.of fun row (c : Fin 3) =>
        (![fderiv ℝ f₂ y (basisVec2 0), fderiv ℝ f₂ y (basisVec2 1), n₂ y] c) row := by
      ext row c; match c with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hEq]; exact hdet₂ y hy
  have hRM₁ : ∀ y ∈ Ω, R y * M₁ y = M₂ y := by
    intro y hy
    dsimp only [R]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdet_M₁ y hy).isUnit, Matrix.mul_one]
  have hM₂TR : ∀ y ∈ Ω, (M₂ y).transpose * R y = (M₁ y).transpose := by
    intro y hy
    dsimp only [R]
    rw [← Matrix.mul_assoc, ← hGram y hy, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (hdet_M₁ y hy).isUnit, Matrix.mul_one]
  have hInnerDeriv_eq : ∀ y ∈ Ω, ∀ (i : Fin 2) (a b : Fin 3),
      inner ℝ (col₁ a y) (fderiv ℝ (col₁ b) y (basisVec2 i)) =
        inner ℝ (col₂ a y) (fderiv ℝ (col₂ b) y (basisVec2 i)) := by
    intro y hy i a b
    have hTang : ∀ (l j : Fin 2),
        inner ℝ (e₁ l y) (fderiv ℝ (e₁ j) y (basisVec2 i)) =
          inner ℝ (e₂ l y) (fderiv ℝ (e₂ j) y (basisVec2 i)) := by
      intro l j
      have hg_eq : ∀ (p q d : Fin 2),
          fderiv ℝ (fun z => inner ℝ (e₁ p z) (e₁ q z)) y (basisVec2 d) =
            fderiv ℝ (fun z => inner ℝ (e₂ p z) (e₂ q z)) y (basisVec2 d) := by
        intro p q d
        have hev : (fun z => inner ℝ (e₁ p z) (e₁ q z)) =ᶠ[𝓝 y]
            (fun z => inner ℝ (e₂ p z) (e₂ q z)) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hy, fun z hz => he_inner z hz p q⟩
        rw [hev.fderiv_eq]
      have h1a := fderiv_inner_apply (he₁_diff y hy j) (he₁_diff y hy l) (basisVec2 i)
      have h1b := fderiv_inner_apply (he₁_diff y hy i) (he₁_diff y hy l) (basisVec2 j)
      have h1c := fderiv_inner_apply (he₁_diff y hy i) (he₁_diff y hy j) (basisVec2 l)
      have h2a := fderiv_inner_apply (he₂_diff y hy j) (he₂_diff y hy l) (basisVec2 i)
      have h2b := fderiv_inner_apply (he₂_diff y hy i) (he₂_diff y hy l) (basisVec2 j)
      have h2c := fderiv_inner_apply (he₂_diff y hy i) (he₂_diff y hy j) (basisVec2 l)
      have s1_ij := fderiv_symm_of_contDiffAt_two (hf₁_c2 y hy) i j
      have s1_il := fderiv_symm_of_contDiffAt_two (hf₁_c2 y hy) i l
      have s1_jl := fderiv_symm_of_contDiffAt_two (hf₁_c2 y hy) j l
      have s2_ij := fderiv_symm_of_contDiffAt_two (hf₂_c2 y hy) i j
      have s2_il := fderiv_symm_of_contDiffAt_two (hf₂_c2 y hy) i l
      have s2_jl := fderiv_symm_of_contDiffAt_two (hf₂_c2 y hy) j l
      have g_a := hg_eq j l i
      have g_b := hg_eq i l j
      have g_c := hg_eq i j l
      have c1_1 : inner ℝ (fderiv ℝ (e₁ j) y (basisVec2 i)) (e₁ l y) =
          inner ℝ (e₁ l y) (fderiv ℝ (e₁ j) y (basisVec2 i)) := real_inner_comm _ _
      have c1_2 : inner ℝ (fderiv ℝ (e₁ i) y (basisVec2 j)) (e₁ l y) =
          inner ℝ (e₁ l y) (fderiv ℝ (e₁ j) y (basisVec2 i)) := by rw [← s1_ij, real_inner_comm]
      have c1_3 : inner ℝ (e₁ j y) (fderiv ℝ (e₁ l) y (basisVec2 i)) =
          inner ℝ (fderiv ℝ (e₁ i) y (basisVec2 l)) (e₁ j y) := by rw [s1_il, real_inner_comm]
      have c1_4 : inner ℝ (e₁ i y) (fderiv ℝ (e₁ l) y (basisVec2 j)) =
          inner ℝ (e₁ i y) (fderiv ℝ (e₁ j) y (basisVec2 l)) := by rw [s1_jl]
      have c2_1 : inner ℝ (fderiv ℝ (e₂ j) y (basisVec2 i)) (e₂ l y) =
          inner ℝ (e₂ l y) (fderiv ℝ (e₂ j) y (basisVec2 i)) := real_inner_comm _ _
      have c2_2 : inner ℝ (fderiv ℝ (e₂ i) y (basisVec2 j)) (e₂ l y) =
          inner ℝ (e₂ l y) (fderiv ℝ (e₂ j) y (basisVec2 i)) := by rw [← s2_ij, real_inner_comm]
      have c2_3 : inner ℝ (e₂ j y) (fderiv ℝ (e₂ l) y (basisVec2 i)) =
          inner ℝ (fderiv ℝ (e₂ i) y (basisVec2 l)) (e₂ j y) := by rw [s2_il, real_inner_comm]
      have c2_4 : inner ℝ (e₂ i y) (fderiv ℝ (e₂ l) y (basisVec2 j)) =
          inner ℝ (e₂ i y) (fderiv ℝ (e₂ j) y (basisVec2 l)) := by rw [s2_jl]
      linarith
    have hMixed1 : ∀ l : Fin 2,
        inner ℝ (e₁ l y) (fderiv ℝ n₁ y (basisVec2 i)) =
          inner ℝ (e₂ l y) (fderiv ℝ n₂ y (basisVec2 i)) := by
      intro l
      rw [hWeing₁ y hy i, hWeing₂ y hy i, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        he_inner y hy l 0, he_inner y hy l 1]
    have hMixed2 : ∀ j : Fin 2,
        inner ℝ (n₁ y) (fderiv ℝ (e₁ j) y (basisVec2 i)) =
          inner ℝ (n₂ y) (fderiv ℝ (e₂ j) y (basisVec2 i)) := by
      intro j
      have h10 : fderiv ℝ (fun z => inner ℝ (n₁ z) (e₁ j z)) y (basisVec2 i) = 0 := by
        have hev : (fun z => inner ℝ (n₁ z) (e₁ j z)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hy, fun z hz => hn₁_orth z hz j⟩
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
      have h20 : fderiv ℝ (fun z => inner ℝ (n₂ z) (e₂ j z)) y (basisVec2 i) = 0 := by
        have hev : (fun z => inner ℝ (n₂ z) (e₂ j z)) =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hy, fun z hz => hn₂_orth z hz j⟩
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
      have h1 := fderiv_inner_apply (hn₁_diff y hy) (he₁_diff y hy j) (basisVec2 i)
      have h2 := fderiv_inner_apply (hn₂_diff y hy) (he₂_diff y hy j) (basisVec2 i)
      have hc1 : inner ℝ (fderiv ℝ n₁ y (basisVec2 i)) (e₁ j y) =
          inner ℝ (e₁ j y) (fderiv ℝ n₁ y (basisVec2 i)) := real_inner_comm _ _
      have hc2 : inner ℝ (fderiv ℝ n₂ y (basisVec2 i)) (e₂ j y) =
          inner ℝ (e₂ j y) (fderiv ℝ n₂ y (basisVec2 i)) := real_inner_comm _ _
      linarith [hMixed1 j]
    have hNorm : inner ℝ (n₁ y) (fderiv ℝ n₁ y (basisVec2 i)) =
        inner ℝ (n₂ y) (fderiv ℝ n₂ y (basisVec2 i)) := by
      have h10 : fderiv ℝ (fun z => inner ℝ (n₁ z) (n₁ z)) y (basisVec2 i) = 0 := by
        have hev : (fun z => inner ℝ (n₁ z) (n₁ z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hy, fun z hz => hn₁_sq z hz⟩
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
      have h20 : fderiv ℝ (fun z => inner ℝ (n₂ z) (n₂ z)) y (basisVec2 i) = 0 := by
        have hev : (fun z => inner ℝ (n₂ z) (n₂ z)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hy, fun z hz => hn₂_sq z hz⟩
        rw [hev.fderiv_eq, fderiv_const_apply]; rfl
      have h1 := fderiv_inner_apply (hn₁_diff y hy) (hn₁_diff y hy) (basisVec2 i)
      have h2 := fderiv_inner_apply (hn₂_diff y hy) (hn₂_diff y hy) (basisVec2 i)
      have hc1 : inner ℝ (fderiv ℝ n₁ y (basisVec2 i)) (n₁ y) =
          inner ℝ (n₁ y) (fderiv ℝ n₁ y (basisVec2 i)) := real_inner_comm _ _
      have hc2 : inner ℝ (fderiv ℝ n₂ y (basisVec2 i)) (n₂ y) =
          inner ℝ (n₂ y) (fderiv ℝ n₂ y (basisVec2 i)) := real_inner_comm _ _
      linarith
    match a, b with
    | 0, 0 => exact hTang 0 0
    | 0, 1 => exact hTang 0 1
    | 0, 2 => exact hMixed1 0
    | 1, 0 => exact hTang 1 0
    | 1, 1 => exact hTang 1 1
    | 1, 2 => exact hMixed1 1
    | 2, 0 => exact hMixed2 0
    | 2, 1 => exact hMixed2 1
    | 2, 2 => exact hNorm
  have hR_diff : ∀ y ∈ Ω, ∀ row s : Fin 3, DifferentiableAt ℝ (fun z => R z row s) y := by
    intro y hy row s
    have hdef : (fun z => R z row s) = fun z => ∑ k : Fin 3, M₂ z row k * (M₁ z)⁻¹ k s := by
      funext z; exact Matrix.mul_apply
    rw [hdef]
    refine DifferentiableAt.fun_sum fun k _ => ?_
    exact (hM₂_diff y hy row k).mul
      (differentiableAt_matrix_inv (hM₁_diff y hy) (hdet_M₁ y hy) k s)
  have hR_fderiv0 : ∀ y ∈ Ω, ∀ row s : Fin 3, fderiv ℝ (fun z => R z row s) y = 0 := by
    intro y hy
    have hdir0 : ∀ i : Fin 2,
        (Matrix.of fun row s : Fin 3 => fderiv ℝ (fun z => R z row s) y (basisVec2 i)) = 0 := by
      intro i
      let dR : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun row s => fderiv ℝ (fun z => R z row s) y (basisVec2 i)
      let dM₁ : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun row c => fderiv ℝ (fun z => M₁ z row c) y (basisVec2 i)
      let dM₂ : Matrix (Fin 3) (Fin 3) ℝ :=
        Matrix.of fun row c => fderiv ℝ (fun z => M₂ z row c) y (basisVec2 i)
      have hprod : dR * M₁ y + R y * dM₁ = dM₂ := by
        ext row c
        have hev : (fun z => ∑ k : Fin 3, R z row k * M₁ z k c) =ᶠ[𝓝 y]
            (fun z => M₂ z row c) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ω, hΩ_open.mem_nhds hy, fun z hz => by
            have := congr_fun (congr_fun (hRM₁ z hz) row) c
            simpa [Matrix.mul_apply] using this⟩
        have h1 := congr_arg (fun T : E2 →L[ℝ] ℝ => T (basisVec2 i)) (hev.fderiv_eq (𝕜 := ℝ))
        rw [fderiv_finset_sum_mul (fun k => hR_diff y hy row k) (fun k => hM₁_diff y hy k c)] at h1
        simpa [Matrix.add_apply, Matrix.mul_apply, dR, dM₁, dM₂, Finset.sum_add_distrib] using h1
      have hM₂TdM : (M₂ y).transpose * dM₂ = (M₁ y).transpose * dM₁ := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, M₁, M₂, dM₁, dM₂, Matrix.of_apply]
        have h1 : ∀ row : Fin 3, fderiv ℝ (fun z => (col₁ b z) row) y (basisVec2 i) =
            (fderiv ℝ (col₁ b) y (basisVec2 i)) row :=
          fun row => fderiv_coord_apply (hcol₁_diff y hy b) row (basisVec2 i)
        have h2 : ∀ row : Fin 3, fderiv ℝ (fun z => (col₂ b z) row) y (basisVec2 i) =
            (fderiv ℝ (col₂ b) y (basisVec2 i)) row :=
          fun row => fderiv_coord_apply (hcol₂_diff y hy b) row (basisVec2 i)
        simp_rw [h1, h2]
        rw [sum_mul_eq_inner (col₁ a y) (fderiv ℝ (col₁ b) y (basisVec2 i)),
          sum_mul_eq_inner (col₂ a y) (fderiv ℝ (col₂ b) y (basisVec2 i))]
        exact (hInnerDeriv_eq y hy i a b).symm
      have hzero : (M₂ y).transpose * dR * M₁ y = 0 := by
        have h1 : (M₂ y).transpose * (dR * M₁ y + R y * dM₁) = (M₂ y).transpose * dM₂ :=
          congr_arg (fun X => (M₂ y).transpose * X) hprod
        rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hM₂TR y hy, hM₂TdM] at h1
        exact add_eq_right.mp h1
      have hu₁ : IsUnit (M₁ y).det := (hdet_M₁ y hy).isUnit
      have hu₂ : IsUnit ((M₂ y).transpose).det := by rw [Matrix.det_transpose]; exact (hdet_M₂ y hy).isUnit
      have hleft : ((M₂ y).transpose)⁻¹ * ((M₂ y).transpose * dR * M₁ y) * (M₁ y)⁻¹ = 0 := by rw [hzero]; simp
      calc dR = ((M₂ y).transpose)⁻¹ * (M₂ y).transpose * dR * (M₁ y * (M₁ y)⁻¹) := by
              rw [Matrix.nonsing_inv_mul _ hu₂, Matrix.mul_nonsing_inv _ hu₁,
                Matrix.one_mul, Matrix.mul_one]
        _ = ((M₂ y).transpose)⁻¹ * ((M₂ y).transpose * dR * M₁ y) * (M₁ y)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 0 := hleft
    intro row s
    ext u
    rw [e2_decomp u, map_add, map_smul, map_smul]
    have h0 := congr_fun (congr_fun (hdir0 0) row) s
    have h1 := congr_fun (congr_fun (hdir0 1) row) s
    simp only [Matrix.of_apply, Matrix.zero_apply] at h0 h1
    rw [h0, h1]
    simp
  have hM_y₀ : M₂ y₀ = M₁ y₀ := by
    ext row c
    match c with
    | 0 => change (e₂ 0 y₀) row = (e₁ 0 y₀) row; dsimp only [e₁, e₂]; rw [he_y₀ 0]
    | 1 => change (e₂ 1 y₀) row = (e₁ 1 y₀) row; dsimp only [e₁, e₂]; rw [he_y₀ 1]
    | 2 => change (n₂ y₀) row = (n₁ y₀) row; rw [hn_y₀]
  have hR_y₀ : R y₀ = 1 := by
    dsimp only [R]
    rw [hM_y₀, Matrix.mul_nonsing_inv _ (hdet_M₁ y₀ hy₀).isUnit]
  have hR_one : ∀ y ∈ Ω, R y = 1 := by
    intro y hy
    ext row s
    have hconst := hΩ_open.is_const_of_fderiv_eq_zero hΩ_preconn
      (fun z hz => (hR_diff z hz row s).differentiableWithinAt)
      (fun z hz => hR_fderiv0 z hz row s) hy hy₀
    rw [hconst, hR_y₀]
  have hM_eq : ∀ y ∈ Ω, M₂ y = M₁ y := by
    intro y hy
    rw [← hRM₁ y hy, hR_one y hy, Matrix.one_mul]
  have hf_fderiv_eq : ∀ y ∈ Ω, fderiv ℝ (fun z => f₂ z - f₁ z) y = 0 := by
    intro y hy
    have h1 : DifferentiableAt ℝ f₁ y := (hf₁_c2 y hy).differentiableAt (by norm_num)
    have h2 : DifferentiableAt ℝ f₂ y := (hf₂_c2 y hy).differentiableAt (by norm_num)
    rw [fderiv_fun_sub h2 h1]
    apply ContinuousLinearMap.ext
    intro u
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply, e2_decomp u,
      map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    have hc0 : fderiv ℝ f₂ y (basisVec2 0) = fderiv ℝ f₁ y (basisVec2 0) := by
      ext row; exact congr_fun (congr_fun (hM_eq y hy) row) 0
    have hc1 : fderiv ℝ f₂ y (basisVec2 1) = fderiv ℝ f₁ y (basisVec2 1) := by
      ext row; exact congr_fun (congr_fun (hM_eq y hy) row) 1
    rw [hc0, hc1, sub_self]
  intro y hy
  refine ⟨?_, ?_, ?_⟩
  · have hdiff : DifferentiableOn ℝ (fun z => f₂ z - f₁ z) Ω := fun z hz =>
      (((hf₂_c2 z hz).differentiableAt (by norm_num)).sub
        ((hf₁_c2 z hz).differentiableAt (by norm_num))).differentiableWithinAt
    have hconst := hΩ_open.is_const_of_fderiv_eq_zero hΩ_preconn hdiff hf_fderiv_eq hy hy₀
    have h0 : f₂ y₀ - f₁ y₀ = 0 := by rw [hf_y₀, sub_self]
    exact (sub_eq_zero.mp (hconst.trans h0)).symm
  · intro j
    ext row
    match j with
    | 0 => exact (congr_fun (congr_fun (hM_eq y hy) row) 0).symm
    | 1 => exact (congr_fun (congr_fun (hM_eq y hy) row) 1).symm
  · ext row
    exact (congr_fun (congr_fun (hM_eq y hy) row) 2).symm

private lemma frame_det_ne_zero_on_chart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {U : Set S2} (hU : IsOpen U) {Fm Nm : S2 → E3}
    (hFm_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 Fm U)
    (hFm_iso : ∀ p ∈ U, ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) Fm p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) Fm p v) = inner ℝ u v)
    (hNm_unit : ∀ p ∈ U, ‖Nm p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (Nm p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) Fm p v) = 0)
    (p₀ : S2) {y : E2} (hyU : (extChartAt (𝓡 2) p₀).symm y ∈ U) :
    (Matrix.of fun row (c : Fin 3) =>
      (![fderiv ℝ (Fm ∘ (extChartAt (𝓡 2) p₀).symm) y (basisVec2 0),
         fderiv ℝ (Fm ∘ (extChartAt (𝓡 2) p₀).symm) y (basisVec2 1),
         Nm ((extChartAt (𝓡 2) p₀).symm y)] c) row).det ≠ 0 := by
  let e := extChartAt (𝓡 2) p₀
  have hy_tgt : y ∈ e.target := by rw [extChartAt_target_S2]; trivial
  have hcomp := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p₀) hy_tgt
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hcomp
  have hdInv_inj : Function.Injective (mfderiv (𝓡 2) (𝓡 2) e.symm y) := by
    intro u₁ u₂ h
    have h1 : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y u₁) = u₁ :=
      congr_arg (fun T => T u₁) hcomp
    have h2 : mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (mfderiv (𝓡 2) (𝓡 2) e.symm y u₂) = u₂ :=
      congr_arg (fun T => T u₂) hcomp
    exact h1.symm.trans ((congr_arg _ h).trans h2)
  intro hdet0
  obtain ⟨w, hw_ne, hw0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  let fm := Fm ∘ e.symm
  have hcomb : w 0 • fderiv ℝ fm y (basisVec2 0) +
      w 1 • fderiv ℝ fm y (basisVec2 1) + w 2 • Nm (e.symm y) = 0 := by
    ext row
    have hrow := congr_fun hw0 row
    simpa [fm, e, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm, add_assoc] using hrow
  have hN_orth : ∀ j : Fin 2, inner ℝ (Nm (e.symm y)) (fderiv ℝ fm y (basisVec2 j)) = 0 := by
    intro j
    rw [fderiv_comp_extChartAt_symm_on hU hFm_c1 p₀ hyU (basisVec2 j)]
    exact (hNm_unit (e.symm y) hyU).2 _
  have hw2 : w 2 = 0 := by
    have hdot := congr_arg (fun z => inner ℝ (Nm (e.symm y)) z) hcomb
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hN_orth 0, hN_orth 1, real_inner_self_eq_norm_sq, (hNm_unit (e.symm y) hyU).1,
      inner_zero_right] at hdot
    simp at hdot
    exact hdot
  rw [hw2, zero_smul, add_zero] at hcomb
  let u : E2 := w 0 • basisVec2 0 + w 1 • basisVec2 1
  have hfu0 : fderiv ℝ fm y u = 0 := by
    dsimp only [u]; rw [map_add, map_smul, map_smul]; exact hcomb
  rw [fderiv_comp_extChartAt_symm_on hU hFm_c1 p₀ hyU u] at hfu0
  have hnorm : inner ℝ (mfderiv (𝓡 2) (𝓡 2) e.symm y u) (mfderiv (𝓡 2) (𝓡 2) e.symm y u) = 0 := by
    rw [← hFm_iso (e.symm y) hyU, hfu0]
    exact inner_zero_left (0 : E3)
  have hu0 : u = 0 := hdInv_inj ((inner_self_eq_zero.mp hnorm).trans (map_zero _).symm)
  have hw0' : w 0 = 0 := by
    have := congr_arg (fun z : E2 => z 0) hu0
    simpa [u, basisVec2] using this
  have hw1' : w 1 = 0 := by
    have := congr_arg (fun z : E2 => z 1) hu0
    simpa [u, basisVec2] using this
  apply hw_ne
  funext i; fin_cases i
  · exact hw0'
  · exact hw1'
  · exact hw2

private lemma weingarten_in_chart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {U : Set S2} (hU : IsOpen U) {Fm Nm : S2 → E3}
    (hFm_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 Fm U)
    (hNm_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 Nm U)
    (hWeing : ∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ, E3) Nm p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) Fm p (B p v))
    (p₀ : S2) {y : E2} (hyU : (extChartAt (𝓡 2) p₀).symm y ∈ U) (i : Fin 2) :
    fderiv ℝ (Nm ∘ (extChartAt (𝓡 2) p₀).symm) y (basisVec2 i) =
      endomInChart B p₀ y 0 i • fderiv ℝ (Fm ∘ (extChartAt (𝓡 2) p₀).symm) y (basisVec2 0) +
      endomInChart B p₀ y 1 i • fderiv ℝ (Fm ∘ (extChartAt (𝓡 2) p₀).symm) y (basisVec2 1) := by
  let e := extChartAt (𝓡 2) p₀
  have hy_tgt : y ∈ e.target := by rw [extChartAt_target_S2]; trivial
  let dInv := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let dFwd := mfderiv (𝓡 2) (𝓡 2) e (e.symm y)
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p₀) hy_tgt
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hcomp
  let w : E2 := dFwd (B (e.symm y) (dInv (basisVec2 i)))
  have hB_eq : B (e.symm y) (dInv (basisVec2 i)) = dInv w :=
    (congr_arg (fun T => T (B (e.symm y) (dInv (basisVec2 i)))) hcomp).symm
  have hw_eq : w = endomInChart B p₀ y 0 i • basisVec2 0 + endomInChart B p₀ y 1 i • basisVec2 1 :=
    e2_decomp w
  have h1 := fderiv_comp_extChartAt_symm_on hU hNm_c1 p₀ hyU (basisVec2 i)
  have h2 := hWeing (e.symm y) hyU (dInv (basisVec2 i))
  have h3 := fderiv_comp_extChartAt_symm_on hU hFm_c1 p₀ hyU w
  rw [h1, h2, hB_eq, ← h3, hw_eq, map_add, map_smul, map_smul]

private lemma local_uniqueness_ball
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    {B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p}
    {U : Set S2} (hU : IsOpen U)
    {F₁ N₁ F₂ N₂ : S2 → E3}
    (hF₁_c3 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F₁ U)
    (hN₁_c2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N₁ U)
    (hF₁_iso : ∀ p ∈ U, ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v) = inner ℝ u v)
    (hN₁_unit : ∀ p ∈ U, ‖N₁ p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N₁ p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v) = 0)
    (hWeing₁ : ∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N₁ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p (B p v))
    (hF₂_c3 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F₂ U)
    (hN₂_c2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N₂ U)
    (hF₂_iso : ∀ p ∈ U, ∀ u v : TangentSpace (𝓡 2) p,
      inner ℝ (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p u) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) = inner ℝ u v)
    (hN₂_unit : ∀ p ∈ U, ‖N₂ p‖ = 1 ∧
      ∀ v : TangentSpace (𝓡 2) p, inner ℝ (N₂ p) (mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) = 0)
    (hWeing₂ : ∀ p ∈ U, ∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N₂ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p (B p v))
    (p₀ : S2) (hp₀ : p₀ ∈ U)
    (hF_eq₀ : F₁ p₀ = F₂ p₀)
    (hdF_eq₀ : ∀ v : TangentSpace (𝓡 2) p₀,
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p₀ v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p₀ v)
    (hN_eq₀ : N₁ p₀ = N₂ p₀) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball (extChartAt (𝓡 2) p₀ p₀) r,
      let q := (extChartAt (𝓡 2) p₀).symm y
      q ∈ U ∧ F₁ q = F₂ q ∧
        (∀ v : TangentSpace (𝓡 2) q,
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q v) ∧
        N₁ q = N₂ q := by
  let e := extChartAt (𝓡 2) p₀
  let y₀ : E2 := e p₀
  have hsymm_y₀ : e.symm y₀ = p₀ := e.left_inv (mem_extChartAt_source p₀)
  have hV_open : IsOpen (e.symm ⁻¹' U) := by
    have hcont : Continuous e.symm := by
      have := continuousOn_extChartAt_symm (I := 𝓡 2) p₀
      rw [extChartAt_target_S2 p₀] at this
      exact continuousOn_univ.mp this
    exact hU.preimage hcont
  have hy₀_V : y₀ ∈ e.symm ⁻¹' U := by simpa [hsymm_y₀] using hp₀
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hV_open y₀ hy₀_V
  have hF₁_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 F₁ U := hF₁_c3.of_le (by norm_num)
  have hF₂_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 F₂ U := hF₂_c3.of_le (by norm_num)
  have hN₁_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 N₁ U := hN₁_c2.of_le (by norm_num)
  have hN₂_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 N₂ U := hN₂_c2.of_le (by norm_num)
  have hres := euclidean_frame_uniqueness
    (Ω := Metric.ball y₀ r) Metric.isOpen_ball (convex_ball y₀ r).isPreconnected
    (Metric.mem_ball_self hr_pos)
    (f₁ := F₁ ∘ e.symm) (n₁ := N₁ ∘ e.symm) (f₂ := F₂ ∘ e.symm) (n₂ := N₂ ∘ e.symm)
    (Bmat := endomInChart B p₀)
    (fun y hy => (contDiffAt_comp_extChartAt_symm_on hU hF₁_c3 p₀ (hball_sub hy)).of_le (by norm_num))
    (fun y hy => (contDiffAt_comp_extChartAt_symm_on hU hF₂_c3 p₀ (hball_sub hy)).of_le (by norm_num))
    (fun y hy => contDiffAt_comp_extChartAt_symm_on hU hN₁_c1 p₀ (hball_sub hy))
    (fun y hy => contDiffAt_comp_extChartAt_symm_on hU hN₂_c1 p₀ (hball_sub hy))
    (fun y hy a b => by
      have hyU := hball_sub hy
      rw [fderiv_comp_extChartAt_symm_on hU hF₁_c1 p₀ hyU,
        fderiv_comp_extChartAt_symm_on hU hF₁_c1 p₀ hyU,
        fderiv_comp_extChartAt_symm_on hU hF₂_c1 p₀ hyU,
        fderiv_comp_extChartAt_symm_on hU hF₂_c1 p₀ hyU]
      exact (hF₁_iso _ hyU _ _).trans (hF₂_iso _ hyU _ _).symm)
    (fun y hy j => by
      have hyU := hball_sub hy
      dsimp only [Function.comp_apply]
      rw [fderiv_comp_extChartAt_symm_on hU hF₁_c1 p₀ hyU]
      exact (hN₁_unit _ hyU).2 _)
    (fun y hy j => by
      have hyU := hball_sub hy
      dsimp only [Function.comp_apply]
      rw [fderiv_comp_extChartAt_symm_on hU hF₂_c1 p₀ hyU]
      exact (hN₂_unit _ hyU).2 _)
    (fun y hy => by
      dsimp only [Function.comp_apply]
      rw [real_inner_self_eq_norm_sq, (hN₁_unit _ (hball_sub hy)).1]; norm_num)
    (fun y hy => by
      dsimp only [Function.comp_apply]
      rw [real_inner_self_eq_norm_sq, (hN₂_unit _ (hball_sub hy)).1]; norm_num)
    (fun y hy i => weingarten_in_chart hU hF₁_c1 hN₁_c1 hWeing₁ p₀ (hball_sub hy) i)
    (fun y hy i => weingarten_in_chart hU hF₂_c1 hN₂_c1 hWeing₂ p₀ (hball_sub hy) i)
    (fun y hy => frame_det_ne_zero_on_chart hU hF₁_c1 hF₁_iso hN₁_unit p₀ (hball_sub hy))
    (fun y hy => frame_det_ne_zero_on_chart hU hF₂_c1 hF₂_iso hN₂_unit p₀ (hball_sub hy))
    (by dsimp only [Function.comp_apply]; rw [hsymm_y₀]; exact hF_eq₀)
    (fun j => by
      rw [fderiv_comp_extChartAt_symm_on hU hF₁_c1 p₀ hy₀_V,
        fderiv_comp_extChartAt_symm_on hU hF₂_c1 p₀ hy₀_V]
      have hcongr : ∀ {q₁ q₂ : S2} (hq : q₁ = q₂) (v : TangentSpace (𝓡 2) q₁),
          (∀ w : TangentSpace (𝓡 2) q₂,
            mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q₂ w = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q₂ w) →
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q₁ v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q₁ v := by
        intro q₁ q₂ hq v hall; subst hq; exact hall v
      exact hcongr hsymm_y₀ _ hdF_eq₀)
    (by dsimp only [Function.comp_apply]; rw [hsymm_y₀]; exact hN_eq₀)
  refine ⟨r, hr_pos, fun y hy => ?_⟩
  have hyU : e.symm y ∈ U := hball_sub hy
  obtain ⟨hf_eq, he_eq, hn_eq⟩ := hres y hy
  refine ⟨hyU, hf_eq, ?_, hn_eq⟩
  intro v
  have hy_tgt : y ∈ e.target := by rw [extChartAt_target_S2]; trivial
  let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p₀) hy_tgt
  simp only [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hcomp
  have hv_eq : mfderiv (𝓡 2) (𝓡 2) e.symm y w = v := congr_arg (fun T => T v) hcomp
  rw [← hv_eq, ← fderiv_comp_extChartAt_symm_on hU hF₁_c1 p₀ hyU w,
    ← fderiv_comp_extChartAt_symm_on hU hF₂_c1 p₀ hyU w, e2_decomp w,
    map_add, map_smul, map_smul, map_add, map_smul, map_smul, he_eq 0, he_eq 1]

theorem bonnet_uniqueness_on_open_connected :
    OMA.R_mo_283568_R1_H2_R1_H1_R1.H2 := by
  intro _ _ B _ U hU_open hU_conn q₀ hq₀ F₁ N₁ F₂ N₂
    hF₁_c3 hN₁_c2 hF₁_iso hN₁_unit hWeing₁
    hF₂_c3 hN₂_c2 hF₂_iso hN₂_unit hWeing₂ hF₀ hdF₀ hN₀
  let A : Set S2 := {p ∈ U | F₁ p = F₂ p ∧
    (∀ v : TangentSpace (𝓡 2) p,
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p v) ∧
    N₁ p = N₂ p}
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ ⟨hp₀U, hFp₀, hdFp₀, hNp₀⟩
    obtain ⟨r, hr_pos, hball⟩ := local_uniqueness_ball hU_open
      hF₁_c3 hN₁_c2 hF₁_iso hN₁_unit hWeing₁
      hF₂_c3 hN₂_c2 hF₂_iso hN₂_unit hWeing₂ p₀ hp₀U hFp₀ hdFp₀ hNp₀
    have hnhds : (extChartAt (𝓡 2) p₀).source ∩
        (extChartAt (𝓡 2) p₀) ⁻¹' Metric.ball (extChartAt (𝓡 2) p₀ p₀) r ∈ 𝓝 p₀ :=
      Filter.inter_mem (extChartAt_source_mem_nhds (I := 𝓡 2) p₀)
        ((continuousAt_extChartAt (I := 𝓡 2) p₀).preimage_mem_nhds
          (Metric.ball_mem_nhds (extChartAt (𝓡 2) p₀ p₀) hr_pos))
    refine Filter.mem_of_superset hnhds ?_
    rintro q ⟨hq_src, hq_ball⟩
    have hq_eq : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q :=
      (extChartAt (𝓡 2) p₀).left_inv hq_src
    have hres := hball (extChartAt (𝓡 2) p₀ q) hq_ball
    have htrans : ∀ {q₁ q₂ : S2} (hq : q₁ = q₂),
        (q₁ ∈ U ∧ F₁ q₁ = F₂ q₁ ∧
          (∀ v : TangentSpace (𝓡 2) q₁,
            mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q₁ v = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q₁ v) ∧
          N₁ q₁ = N₂ q₁) →
        q₂ ∈ A := by
      intro q₁ q₂ hq h; subst hq; exact h
    exact htrans hq_eq hres
  have hUA_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    intro p₀ ⟨hp₀U, hp₀_notA⟩
    let e := extChartAt (𝓡 2) p₀
    have hF₁_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 F₁ U := hF₁_c3.of_le (by norm_num)
    have hF₂_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 F₂ U := hF₂_c3.of_le (by norm_num)
    have hN₁_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 N₁ U := hN₁_c2.of_le (by norm_num)
    have hN₂_c1 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 N₂ U := hN₂_c2.of_le (by norm_num)
    have hp₀_src : p₀ ∈ e.source := mem_extChartAt_source (I := 𝓡 2) p₀
    have hW_open : IsOpen (U ∩ e.source) := hU_open.inter (isOpen_extChartAt_source (I := 𝓡 2) p₀)
    have hF₁_cont : ContinuousAt F₁ p₀ := (hF₁_c1 p₀ hp₀U).continuousWithinAt.continuousAt (hU_open.mem_nhds hp₀U)
    have hF₂_cont : ContinuousAt F₂ p₀ := (hF₂_c1 p₀ hp₀U).continuousWithinAt.continuousAt (hU_open.mem_nhds hp₀U)
    have hN₁_cont : ContinuousAt N₁ p₀ := (hN₁_c1 p₀ hp₀U).continuousWithinAt.continuousAt (hU_open.mem_nhds hp₀U)
    have hN₂_cont : ContinuousAt N₂ p₀ := (hN₂_c1 p₀ hp₀U).continuousWithinAt.continuousAt (hU_open.mem_nhds hp₀U)
    have hnot : F₁ p₀ ≠ F₂ p₀ ∨ N₁ p₀ ≠ N₂ p₀ ∨
        ∃ v : TangentSpace (𝓡 2) p₀,
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ p₀ v ≠ mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ p₀ v := by
      by_contra h
      push Not at h
      exact hp₀_notA ⟨hp₀U, h.1, h.2.2, h.2.1⟩
    rcases hnot with hFne | hNne | ⟨v, hvne⟩
    · have hev : ∀ᶠ q in 𝓝 p₀, F₁ q - F₂ q ≠ 0 :=
        (hF₁_cont.sub hF₂_cont).eventually_ne (sub_ne_zero.mpr hFne)
      filter_upwards [hU_open.mem_nhds hp₀U, hev] with q hqU hqne
      exact ⟨hqU, fun hqA => hqne (sub_eq_zero.mpr hqA.2.1)⟩
    · have hev : ∀ᶠ q in 𝓝 p₀, N₁ q - N₂ q ≠ 0 :=
        (hN₁_cont.sub hN₂_cont).eventually_ne (sub_ne_zero.mpr hNne)
      filter_upwards [hU_open.mem_nhds hp₀U, hev] with q hqU hqne
      exact ⟨hqU, fun hqA => hqne (sub_eq_zero.mpr hqA.2.2.2)⟩
    · let y₀ : E2 := e p₀
      have hsymm_y₀ : e.symm y₀ = p₀ := e.left_inv hp₀_src
      have hy₀U : (extChartAt (𝓡 2) p₀).symm y₀ ∈ U := by rw [hsymm_y₀]; exact hp₀U
      let w : E2 := v
      have hf₁_c2 : ContDiffAt ℝ 2 (F₁ ∘ e.symm) y₀ :=
        (contDiffAt_comp_extChartAt_symm_on hU_open hF₁_c3 p₀ hy₀U).of_le (by norm_num)
      have hf₂_c2 : ContDiffAt ℝ 2 (F₂ ∘ e.symm) y₀ :=
        (contDiffAt_comp_extChartAt_symm_on hU_open hF₂_c3 p₀ hy₀U).of_le (by norm_num)
      have hdf₁_cont : ContinuousAt (fun q => fderiv ℝ (F₁ ∘ e.symm) (e q) w) p₀ := by
        have h1 : ContinuousAt (fun y => fderiv ℝ (F₁ ∘ e.symm) y w) y₀ :=
          ((hf₁_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
        exact ContinuousAt.comp (f := fun q => (extChartAt (𝓡 2) p₀) q) h1
          (continuousAt_extChartAt (I := 𝓡 2) p₀)
      have hdf₂_cont : ContinuousAt (fun q => fderiv ℝ (F₂ ∘ e.symm) (e q) w) p₀ := by
        have h1 : ContinuousAt (fun y => fderiv ℝ (F₂ ∘ e.symm) y w) y₀ :=
          ((hf₂_c2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).continuousAt
        exact ContinuousAt.comp (f := fun q => (extChartAt (𝓡 2) p₀) q) h1
          (continuousAt_extChartAt (I := 𝓡 2) p₀)
      have hself : ∀ (G : S2 → E3), ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 1 G U →
          fderiv ℝ (G ∘ e.symm) (e p₀) w = mfderiv (𝓡 2) 𝓘(ℝ, E3) G p₀ v := by
        intro G hG
        have hGd : MDifferentiableAt (𝓡 2) 𝓘(ℝ, E3) G p₀ :=
          ((hG p₀ hp₀U).contMDiffAt (hU_open.mem_nhds hp₀U)).mdifferentiableAt (by simp)
        have h2 : fderiv ℝ (G ∘ (extChartAt (𝓡 2) p₀).symm) (extChartAt (𝓡 2) p₀ p₀) =
            mfderiv (𝓡 2) 𝓘(ℝ, E3) G p₀ := by
          rw [hGd.mfderiv]
          simp only [writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
          rfl
        exact congr_arg (fun T => T v) h2
      have hne0 : fderiv ℝ (F₁ ∘ e.symm) (e p₀) w ≠ fderiv ℝ (F₂ ∘ e.symm) (e p₀) w := by
        rw [hself F₁ hF₁_c1, hself F₂ hF₂_c1]
        exact hvne
      have hev : ∀ᶠ q in 𝓝 p₀, fderiv ℝ (F₁ ∘ e.symm) (e q) w - fderiv ℝ (F₂ ∘ e.symm) (e q) w ≠ 0 :=
        (hdf₁_cont.sub hdf₂_cont).eventually_ne (sub_ne_zero.mpr hne0)
      filter_upwards [hW_open.mem_nhds ⟨hp₀U, hp₀_src⟩, hev] with q ⟨hqU, hq_src⟩ hqne
      refine ⟨hqU, fun hqA => hqne (sub_eq_zero.mpr ?_)⟩
      have hsymm_q : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) = q := e.left_inv hq_src
      have hqU' : (extChartAt (𝓡 2) p₀).symm (extChartAt (𝓡 2) p₀ q) ∈ U := by rw [hsymm_q]; exact hqU
      rw [fderiv_comp_extChartAt_symm_on hU_open hF₁_c1 p₀ hqU' w,
        fderiv_comp_extChartAt_symm_on hU_open hF₂_c1 p₀ hqU' w]
      have hcongr3 : ∀ {q₁ q₂ : S2} (hq : q₁ = q₂) (x : TangentSpace (𝓡 2) q₁),
          (∀ z : TangentSpace (𝓡 2) q₂,
            mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q₂ z = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q₂ z) →
          mfderiv (𝓡 2) 𝓘(ℝ, E3) F₁ q₁ x = mfderiv (𝓡 2) 𝓘(ℝ, E3) F₂ q₁ x := by
        intro q₁ q₂ hq x hall; subst hq; exact hall x
      exact hcongr3 hsymm_q _ hqA.2.2.1
  have hU_sub : U ⊆ A := hU_conn.isPreconnected.subset_left_of_subset_union hA_open hUA_open
    disjoint_sdiff_self_right (fun p hp => by by_cases hpA : p ∈ A; exact Or.inl hpA; exact Or.inr ⟨hp, hpA⟩)
    ⟨q₀, hq₀, hq₀, hF₀, hdF₀, hN₀⟩
  intro p hp
  have hpA := hU_sub hp
  exact ⟨hpA.2.1, hpA.2.2.2⟩

end OMA.P_mo_283568_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H1_R1.H2 :=
  OMA.P_mo_283568_R1_H2_R1_H1_R1_H2.bonnet_uniqueness_on_open_connected

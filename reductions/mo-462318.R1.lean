import OMAStatements.S_mo_462318
import Mathlib

/-!
Local-to-global reduction for the bi-Lipschitz stable homeomorphism theorem on spheres

We reduce `OMA.S_mo_462318.main` to three standard components:
- Dimension `0` is proved directly.
- `H1`: Dimension `1` (the circle `Sph 1`).
- `H2`: For `n >= 2`, every globally bi-Lipschitz `TopStable` permutation of `EuclideanSpace ℝ (Fin n)`
  is Frechet differentiable at some point with strictly positive Jacobian determinant
  (Rademacher differentiability plus orientation preservation).
- `H3`: For `n >= 2`, every `K`-bi-Lipschitz permutation of `EuclideanSpace ℝ (Fin n)` that is
  sufficiently `C^0`-close to the identity on the unit ball is `LipStable`
  (the Sullivan-Tukia-Vaisala local bi-Lipschitz stabilization principle).

The reduction itself proves:
1. Dimension `0` directly.
2. Exact chordal-distance identities for stereographic projection and the global bi-Lipschitz
   correspondence between pole-fixing bi-Lipschitz maps on `Sph n` and bi-Lipschitz maps on `ℝ^n`.
3. Radial-cutoff Banach-contraction pushes on `ℝ^n`, giving transitivity of bi-Lipschitz open-fixing
   maps on `Sph n` (`n >= 1`) and descent of `TopStable` from `Sph n` to `ℝ^n` (`n >= 2`) via
   two-segment avoidance paths.
4. `LipStable` for all orientation-preserving affine maps on `ℝ^n` (translations, transvections,
   positive diagonal scalings, and `GL^+(n, ℝ)` via `Matrix.diagonal_transvection_induction`).
5. Rescaling around the differentiability point from `H2` to match `H3`.

-- Credit: @bigdegenenergy
-/

open OMA.S_mo_462318

namespace OMA.R_mo_462318_R1

private abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-! Section 0: Elementary real inequalities -/

private lemma abs_max_zero_sub_le (a b : ℝ) : |max (0 : ℝ) a - max 0 b| ≤ |a - b| := by
  rw [max_comm 0 a, max_comm 0 b]
  exact abs_max_sub_max_le_abs a b 0

private lemma abs_min_const_sub_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  rw [abs_le]
  constructor <;>
  · rcases le_total c a with ha | ha <;> rcases le_total c b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      linarith [le_abs_self (a - b), neg_le_abs (a - b)]

/-! Section 1: Basic group properties -/

private lemma isHomeo_of_isBiLipschitz {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsHomeo g := by
  rcases hg with ⟨K, h1, h2⟩
  exact ⟨h1.continuous, h2.continuous⟩

private lemma isHomeo_inv {X : Type} [TopologicalSpace X] {g : Equiv.Perm X} (hg : IsHomeo g) :
    IsHomeo g⁻¹ := ⟨hg.2, hg.1⟩

private lemma isHomeo_mul {X : Type} [TopologicalSpace X] {f g : Equiv.Perm X}
    (hf : IsHomeo f) (hg : IsHomeo g) : IsHomeo (f * g) :=
  ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩

private lemma isBiLipschitz_one {X : Type} [PseudoMetricSpace X] : IsBiLipschitz (1 : Equiv.Perm X) :=
  ⟨1, LipschitzWith.id, LipschitzWith.id⟩

private lemma isBiLipschitz_inv {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsBiLipschitz g⁻¹ := by
  rcases hg with ⟨K, h1, h2⟩
  exact ⟨K, h2, h1⟩

private lemma isBiLipschitz_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : IsBiLipschitz f) (hg : IsBiLipschitz g) : IsBiLipschitz (f * g) := by
  rcases hf with ⟨Kf, hf1, hf2⟩
  rcases hg with ⟨Kg, hg1, hg2⟩
  refine ⟨Kf * Kg, ?_, ?_⟩
  · exact hf1.comp hg1
  · rw [mul_comm]; exact hg2.comp hf2

private lemma fixesOpen_inv {X : Type} [TopologicalSpace X] {g : Equiv.Perm X}
    (hg : FixesOpen g) : FixesOpen g⁻¹ := by
  rcases hg with ⟨U, hU, hne, hfix⟩
  refine ⟨U, hU, hne, fun x hx => ?_⟩
  change g.symm x = x
  rw [Equiv.symm_apply_eq]
  exact (hfix x hx).symm

private lemma fixesOpen_conj {X : Type} [TopologicalSpace X] {h g : Equiv.Perm X}
    (hh : IsHomeo h) (hg : FixesOpen g) : FixesOpen (h * g * h⁻¹) := by
  rcases hg with ⟨U, hU, ⟨u, hu⟩, hfix⟩
  refine ⟨h.symm ⁻¹' U, hU.preimage hh.2, ⟨h u, by simpa using hu⟩, fun x hx => ?_⟩
  change h (g (h.symm x)) = x
  rw [hfix (h.symm x) hx, Equiv.apply_symm_apply]

private lemma topStable_one {X : Type} [TopologicalSpace X] : TopStable (1 : Equiv.Perm X) :=
  ⟨[], by simp, rfl⟩

private lemma topStable_single {X : Type} [TopologicalSpace X] {g : Equiv.Perm X}
    (h1 : IsHomeo g) (h2 : FixesOpen g) : TopStable g :=
  ⟨[g], by simpa using And.intro h1 h2, by simp⟩

private lemma topStable_mul {X : Type} [TopologicalSpace X] {f g : Equiv.Perm X}
    (hf : TopStable f) (hg : TopStable g) : TopStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

private lemma lipStable_one {X : Type} [PseudoMetricSpace X] : LipStable (1 : Equiv.Perm X) :=
  ⟨[], by simp, rfl⟩

private lemma lipStable_single {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (h1 : IsBiLipschitz g) (h2 : FixesOpen g) : LipStable g :=
  ⟨[g], by simpa using And.intro h1 h2, by simp⟩

private lemma lipStable_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : LipStable f) (hg : LipStable g) : LipStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

private lemma list_prod_reverse_inv {G : Type*} [Group G] (l : List G) :
    (l.reverse.map (·⁻¹)).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ih, List.prod_cons, mul_inv_rev]

private lemma lipStable_inv {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : LipStable f⁻¹ := by
  rcases hf with ⟨l, hl, rfl⟩
  refine ⟨l.reverse.map (·⁻¹), ?_, list_prod_reverse_inv l⟩
  intro g hg
  rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
  have hx' := hl x (List.mem_reverse.mp hx)
  exact ⟨isBiLipschitz_inv hx'.1, fixesOpen_inv hx'.2⟩

private lemma list_prod_conj {G : Type*} [Group G] (h : G) (l : List G) :
    (l.map (fun g => h * g * h⁻¹)).prod = h * l.prod * h⁻¹ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    group

private lemma lipStable_conj {X : Type} [PseudoMetricSpace X] {h f : Equiv.Perm X}
    (hh : IsBiLipschitz h) (hf : LipStable f) : LipStable (h * f * h⁻¹) := by
  rcases hf with ⟨l, hl, rfl⟩
  refine ⟨l.map (fun g => h * g * h⁻¹), ?_, list_prod_conj h l⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
  have hgb := hl g hg
  exact ⟨isBiLipschitz_mul (isBiLipschitz_mul hh hgb.1) (isBiLipschitz_inv hh),
    fixesOpen_conj (isHomeo_of_isBiLipschitz hh) hgb.2⟩

private lemma topStable_of_lipStable {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : TopStable f := by
  rcases hf with ⟨l, hl, rfl⟩
  exact ⟨l, fun g hg => ⟨isHomeo_of_isBiLipschitz (hl g hg).1, (hl g hg).2⟩, rfl⟩

private lemma lipStable_of_agree_and_fix {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : IsBiLipschitz f) (hg : IsBiLipschitz g) (hgfix : FixesOpen g)
    (hagree : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, g x = f x) :
    LipStable f := by
  have h1 : LipStable g := lipStable_single hg hgfix
  have h2 : LipStable (g⁻¹ * f) := by
    refine lipStable_single (isBiLipschitz_mul (isBiLipschitz_inv hg) hf) ?_
    rcases hagree with ⟨V, hV, hne, hag⟩
    refine ⟨V, hV, hne, fun x hx => ?_⟩
    change g.symm (f x) = x
    rw [Equiv.symm_apply_eq]
    exact (hag x hx).symm
  have heq : f = g * (g⁻¹ * f) := by group
  rw [heq]
  exact lipStable_mul h1 h2

/-! Section 2: Dimension 0 -/

private lemma case_zero (f : Equiv.Perm (Sph 0)) (htop : TopStable f) : LipStable f := by
  have hfix_eq_one : ∀ g : Equiv.Perm (Sph 0), FixesOpen g → g = 1 := by
    rintro g ⟨U, -, ⟨u, hu⟩, hfix⟩
    have hgu : g u = u := hfix u hu
    have hcoord : ∀ y : Sph 0, (y : Euc 1) 0 = 1 ∨ (y : Euc 1) 0 = -1 := by
      intro y
      have hy : ‖(y : Euc 1)‖ = 1 := by simp
      have hsq : ((y : Euc 1) 0) ^ 2 = 1 := by
        have h1 := EuclideanSpace.norm_sq_eq (y : Euc 1)
        rw [hy, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at h1
        exact h1.symm
      exact sq_eq_one_iff.mp hsq
    have h1 : ∀ y : Sph 0, y = u ∨ y = -u := by
      intro y
      rcases hcoord y with hy' | hy' <;> rcases hcoord u with hu' | hu'
      · left; apply Subtype.ext; ext i; fin_cases i; exact hy'.trans hu'.symm
      · right; apply Subtype.ext; ext i; fin_cases i
        change (y : Euc 1) 0 = -((u : Euc 1) 0)
        rw [hy', hu']; norm_num
      · right; apply Subtype.ext; ext i; fin_cases i
        change (y : Euc 1) 0 = -((u : Euc 1) 0)
        rw [hy', hu']
      · left; apply Subtype.ext; ext i; fin_cases i; exact hy'.trans hu'.symm
    ext1 x
    rcases h1 x with rfl | rfl
    · exact hgu
    · rcases h1 (g (-u)) with h | h
      · exfalso
        have hinj : (-u : Sph 0) = u := g.injective (h.trans hgu.symm)
        have hne : (-u : Sph 0) ≠ u := by
          intro heq
          have h0 : (u : Euc 1) 0 = 0 := by
            have := congrArg (fun z : Sph 0 => (z : Euc 1) 0) heq
            change -((u : Euc 1) 0) = (u : Euc 1) 0 at this
            linarith
          rcases hcoord u with hu' | hu' <;> linarith
        exact hne hinj
      · exact h
  rcases htop with ⟨l, hl, rfl⟩
  have hprod : l.prod = 1 := by
    induction l with
    | nil => rfl
    | cons a t ih =>
      have ha : a = 1 := hfix_eq_one a (hl a (by simp)).2
      rw [List.prod_cons, ha, one_mul]
      exact ih (fun g hg => hl g (by simp [hg]))
  rw [hprod]
  exact lipStable_one

/-! Section 3: Stereographic chordal distance identities and BiLip(S^n, v) <-> BiLip(R^n) -/

open scoped InnerProductSpace

private noncomputable def stereoChart {n : ℕ} (v : Sph n) : OpenPartialHomeomorph (Sph n) (Euc n) :=
  letI : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  stereographic' n v

private lemma stereoChart_source {n : ℕ} (v : Sph n) :
    (stereoChart v).source = {v}ᶜ := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact stereographic'_source v

private lemma stereoChart_target {n : ℕ} (v : Sph n) :
    (stereoChart v).target = Set.univ := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  exact stereographic'_target v

private lemma stereo_symm_ne {n : ℕ} (v : Sph n) (u : Euc n) :
    (stereoChart v).symm u ≠ v := by
  have hmem : (stereoChart v).symm u ∈ (stereoChart v).source :=
    (stereoChart v).map_target (by rw [stereoChart_target]; trivial)
  rw [stereoChart_source] at hmem
  exact hmem

private lemma stereo_left_inv_of_ne {n : ℕ} (v : Sph n) {x : Sph n} (hx : x ≠ v) :
    (stereoChart v).symm (stereoChart v x) = x :=
  (stereoChart v).left_inv (by rw [stereoChart_source]; exact hx)

private lemma stereo_right_inv_all {n : ℕ} (v : Sph n) (u : Euc n) :
    stereoChart v ((stereoChart v).symm u) = u :=
  (stereoChart v).right_inv (by rw [stereoChart_target]; trivial)

private lemma stereo_dist_pole {n : ℕ} (v : Sph n) (u : Euc n) :
    dist ((stereoChart v).symm u) v = 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  change dist ((stereographic' n v).symm u) v = 4 / Real.sqrt (‖u‖ ^ 2 + 4)
  set U : (ℝ ∙ (v : Euc (n + 1)))ᗮ ≃ₗᵢ[ℝ] Euc n :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  set w : (ℝ ∙ (v : Euc (n + 1)))ᗮ := U.symm u
  have hw_norm : ‖(w : Euc (n + 1))‖ = ‖u‖ := U.symm.norm_map u
  have hvw : ⟪(v : Euc (n + 1)), (w : Euc (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
  have hwv : ⟪(w : Euc (n + 1)), (v : Euc (n + 1))⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hvw
  have hv1 : ‖(v : Euc (n + 1))‖ = 1 := by simp
  have hx1 : ‖((stereographic' n v).symm u : Euc (n + 1))‖ = 1 := by simp
  have hpos : 0 < ‖u‖ ^ 2 + 4 := by positivity
  have hsq : dist ((stereographic' n v).symm u) v ^ 2 = (4 / Real.sqrt (‖u‖ ^ 2 + 4)) ^ 2 := by
    change ‖((stereographic' n v).symm u : Euc (n + 1)) - (v : Euc (n + 1))‖ ^ 2 = _
    rw [norm_sub_sq_real, hx1, hv1]
    have hinner : ⟪((stereographic' n v).symm u : Euc (n + 1)), (v : Euc (n + 1))⟫_ℝ =
        (‖u‖ ^ 2 + 4)⁻¹ * (‖u‖ ^ 2 - 4) := by
      rw [stereographic'_symm_apply]
      change ⟪(‖(w : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w : Euc (n + 1)) +
        (‖(w : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (‖(w : Euc (n + 1))‖ ^ 2 - 4) • (v : Euc (n + 1)),
        (v : Euc (n + 1))⟫_ℝ = _
      rw [inner_add_left]
      simp only [inner_smul_left, RCLike.conj_to_real]
      rw [hwv, real_inner_self_eq_norm_sq, hv1, hw_norm]
      ring
    rw [hinner, div_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  have h1 : 0 ≤ dist ((stereographic' n v).symm u) v := dist_nonneg
  have h2 : 0 ≤ 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by positivity
  nlinarith

private lemma stereo_dist_points {n : ℕ} (v : Sph n) (u₁ u₂ : Euc n) :
    dist ((stereoChart v).symm u₁) ((stereoChart v).symm u₂) =
      4 * dist u₁ u₂ / (Real.sqrt (‖u₁‖ ^ 2 + 4) * Real.sqrt (‖u₂‖ ^ 2 + 4)) := by
  have : Fact (Module.finrank ℝ (Euc (n + 1)) = n + 1) :=
    Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  change dist ((stereographic' n v).symm u₁) ((stereographic' n v).symm u₂) = _
  set U : (ℝ ∙ (v : Euc (n + 1)))ᗮ ≃ₗᵢ[ℝ] Euc n :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton n (ne_zero_of_mem_unit_sphere v)).repr
  set w₁ : (ℝ ∙ (v : Euc (n + 1)))ᗮ := U.symm u₁
  set w₂ : (ℝ ∙ (v : Euc (n + 1)))ᗮ := U.symm u₂
  have hw1 : ‖(w₁ : Euc (n + 1))‖ = ‖u₁‖ := U.symm.norm_map u₁
  have hw2 : ‖(w₂ : Euc (n + 1))‖ = ‖u₂‖ := U.symm.norm_map u₂
  have hww : ⟪(w₁ : Euc (n + 1)), (w₂ : Euc (n + 1))⟫_ℝ = ⟪u₁, u₂⟫_ℝ := U.symm.inner_map_map u₁ u₂
  have hvw1 : ⟪(v : Euc (n + 1)), (w₁ : Euc (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₁.2
  have hw1v : ⟪(w₁ : Euc (n + 1)), (v : Euc (n + 1))⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hvw1
  have hvw2 : ⟪(v : Euc (n + 1)), (w₂ : Euc (n + 1))⟫_ℝ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₂.2
  have hv1 : ‖(v : Euc (n + 1))‖ = 1 := by simp
  have hx1 : ‖((stereographic' n v).symm u₁ : Euc (n + 1))‖ = 1 := by simp
  have hx2 : ‖((stereographic' n v).symm u₂ : Euc (n + 1))‖ = 1 := by simp
  have hp1 : 0 < ‖u₁‖ ^ 2 + 4 := by positivity
  have hp2 : 0 < ‖u₂‖ ^ 2 + 4 := by positivity
  have hsq : dist ((stereographic' n v).symm u₁) ((stereographic' n v).symm u₂) ^ 2 =
      (4 * dist u₁ u₂ / (Real.sqrt (‖u₁‖ ^ 2 + 4) * Real.sqrt (‖u₂‖ ^ 2 + 4))) ^ 2 := by
    change ‖((stereographic' n v).symm u₁ : Euc (n + 1)) -
        ((stereographic' n v).symm u₂ : Euc (n + 1))‖ ^ 2 = _
    rw [norm_sub_sq_real, hx1, hx2, dist_eq_norm, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, norm_sub_sq_real]
    have hinner : ⟪((stereographic' n v).symm u₁ : Euc (n + 1)),
        ((stereographic' n v).symm u₂ : Euc (n + 1))⟫_ℝ =
        (‖u₁‖ ^ 2 + 4)⁻¹ * (‖u₂‖ ^ 2 + 4)⁻¹ *
          (16 * ⟪u₁, u₂⟫_ℝ + (‖u₁‖ ^ 2 - 4) * (‖u₂‖ ^ 2 - 4)) := by
      rw [stereographic'_symm_apply, stereographic'_symm_apply]
      change ⟪(‖(w₁ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w₁ : Euc (n + 1)) +
        (‖(w₁ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (‖(w₁ : Euc (n + 1))‖ ^ 2 - 4) • (v : Euc (n + 1)),
        (‖(w₂ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (w₂ : Euc (n + 1)) +
        (‖(w₂ : Euc (n + 1))‖ ^ 2 + 4)⁻¹ • (‖(w₂ : Euc (n + 1))‖ ^ 2 - 4) • (v : Euc (n + 1))⟫_ℝ = _
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [hww, hvw2, hw1v, real_inner_self_eq_norm_sq, hv1, hw1, hw2]
      ring
    rw [hinner]
    field_simp
    ring
  have h1 : 0 ≤ dist ((stereographic' n v).symm u₁) ((stereographic' n v).symm u₂) := dist_nonneg
  have h2 : 0 ≤ 4 * dist u₁ u₂ / (Real.sqrt (‖u₁‖ ^ 2 + 4) * Real.sqrt (‖u₂‖ ^ 2 + 4)) := by
    positivity
  nlinarith

private noncomputable def sphToEuc {n : ℕ} (v : Sph n) (f : Equiv.Perm (Sph n)) (hfv : f v = v) :
    Equiv.Perm (Euc n) where
  toFun u := stereoChart v (f ((stereoChart v).symm u))
  invFun u := stereoChart v (f.symm ((stereoChart v).symm u))
  left_inv u := by
    dsimp only
    have hne : f ((stereoChart v).symm u) ≠ v := by
      intro h
      exact stereo_symm_ne v u (f.injective (h.trans hfv.symm))
    rw [stereo_left_inv_of_ne v hne, Equiv.symm_apply_apply, stereo_right_inv_all]
  right_inv u := by
    dsimp only
    have hfv' : f.symm v = v := by rw [Equiv.symm_apply_eq]; exact hfv.symm
    have hne : f.symm ((stereoChart v).symm u) ≠ v := by
      intro h
      exact stereo_symm_ne v u (f.symm.injective (h.trans hfv'.symm))
    rw [stereo_left_inv_of_ne v hne, Equiv.apply_symm_apply, stereo_right_inv_all]

private noncomputable def eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) :
    Equiv.Perm (Sph n) := by
  classical
  exact
    { toFun := fun x => if x = v then v else (stereoChart v).symm (F (stereoChart v x))
      invFun := fun x => if x = v then v else (stereoChart v).symm (F.symm (stereoChart v x))
      left_inv := fun x => by
        by_cases hx : x = v
        · simp [hx]
        · simp only [hx, ↓reduceIte, stereo_symm_ne v, stereo_right_inv_all,
            Equiv.symm_apply_apply, stereo_left_inv_of_ne v hx]
      right_inv := fun x => by
        by_cases hx : x = v
        · simp [hx]
        · simp only [hx, ↓reduceIte, stereo_symm_ne v, stereo_right_inv_all,
            Equiv.apply_symm_apply, stereo_left_inv_of_ne v hx] }

private lemma eucToSph_pole {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) :
    eucToSph v F v = v := by
  classical
  simp [eucToSph]

private lemma eucToSph_symm_apply {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) (u : Euc n) :
    eucToSph v F ((stereoChart v).symm u) = (stereoChart v).symm (F u) := by
  classical
  simp [eucToSph, stereo_symm_ne v u, stereo_right_inv_all]

private lemma eucToSph_mul {n : ℕ} (v : Sph n) (F G : Equiv.Perm (Euc n)) :
    eucToSph v (F * G) = eucToSph v F * eucToSph v G := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph]
  · simp [eucToSph, hx, stereo_symm_ne v, stereo_right_inv_all]

private lemma eucToSph_one {n : ℕ} (v : Sph n) :
    eucToSph v (1 : Equiv.Perm (Euc n)) = 1 := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph]
  · simp [eucToSph, hx, stereo_left_inv_of_ne v hx]

private lemma eucToSph_inv {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n)) :
    (eucToSph v F).symm = eucToSph v F.symm := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph]
  · simp [eucToSph, hx]

private lemma eucToSph_sphToEuc {n : ℕ} (v : Sph n) (f : Equiv.Perm (Sph n)) (hfv : f v = v) :
    eucToSph v (sphToEuc v f hfv) = f := by
  classical
  ext1 x
  by_cases hx : x = v
  · rw [hx]; simp [eucToSph, hfv]
  · have hne : f x ≠ v := fun h => hx (f.injective (h.trans hfv.symm))
    simp [eucToSph, sphToEuc, hx, stereo_left_inv_of_ne v hx, stereo_left_inv_of_ne v hne]

private lemma sphToEuc_mul {n : ℕ} (v : Sph n) (f g : Equiv.Perm (Sph n))
    (hfv : f v = v) (hgv : g v = v) :
    sphToEuc v (f * g) (by simp [hfv, hgv]) = sphToEuc v f hfv * sphToEuc v g hgv := by
  ext1 u
  have hne : g ((stereoChart v).symm u) ≠ v :=
    fun h => stereo_symm_ne v u (g.injective (h.trans hgv.symm))
  simp [sphToEuc, stereo_left_inv_of_ne v hne]

private lemma isBiLipschitz_sphToEuc {n : ℕ} (v : Sph n) (f : Equiv.Perm (Sph n))
    (hfv : f v = v) (hlip : IsBiLipschitz f) : IsBiLipschitz (sphToEuc v f hfv) := by
  rcases hlip with ⟨K, hf1, hf2⟩
  have hlip_dir : ∀ (g : Equiv.Perm (Sph n)) (hgv : g v = v),
      LipschitzWith K g → LipschitzWith K g.symm →
      LipschitzWith (K ^ 3) (sphToEuc v g hgv) := by
    intro g hgv hg1 hg2
    rw [lipschitzWith_iff_dist_le_mul]
    intro u₁ u₂
    set x₁ := (stereoChart v).symm u₁
    set x₂ := (stereoChart v).symm u₂
    set u₁' := sphToEuc v g hgv u₁
    set u₂' := sphToEuc v g hgv u₂
    have hx1' : (stereoChart v).symm u₁' = g x₁ := by
      have hne : g x₁ ≠ v := fun h => stereo_symm_ne v u₁ (g.injective (h.trans hgv.symm))
      exact stereo_left_inv_of_ne v hne
    have hx2' : (stereoChart v).symm u₂' = g x₂ := by
      have hne : g x₂ ≠ v := fun h => stereo_symm_ne v u₂ (g.injective (h.trans hgv.symm))
      exact stereo_left_inv_of_ne v hne
    have hK_nonneg : (0 : ℝ) ≤ K := K.coe_nonneg
    have hdist_g : dist (g x₁) (g x₂) ≤ K * dist x₁ x₂ := hg1.dist_le_mul x₁ x₂
    have hgv' : g.symm v = v := by rw [Equiv.symm_apply_eq]; exact hgv.symm
    have hpole1 : dist x₁ v ≤ K * dist (g x₁) v := by
      have h := hg2.dist_le_mul (g x₁) v
      simp only [Equiv.symm_apply_apply, hgv'] at h
      exact h
    have hpole2 : dist x₂ v ≤ K * dist (g x₂) v := by
      have h := hg2.dist_le_mul (g x₂) v
      simp only [Equiv.symm_apply_apply, hgv'] at h
      exact h
    rw [← hx1', stereo_dist_pole v u₁', stereo_dist_pole v u₁] at hpole1
    rw [← hx2', stereo_dist_pole v u₂', stereo_dist_pole v u₂] at hpole2
    rw [← hx1', ← hx2', stereo_dist_points v u₁' u₂', stereo_dist_points v u₁ u₂] at hdist_g
    set s₁ := Real.sqrt (‖u₁‖ ^ 2 + 4)
    set s₂ := Real.sqrt (‖u₂‖ ^ 2 + 4)
    set s₁' := Real.sqrt (‖u₁'‖ ^ 2 + 4)
    set s₂' := Real.sqrt (‖u₂'‖ ^ 2 + 4)
    have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
    have hs1' : 0 < s₁' := Real.sqrt_pos.mpr (by positivity)
    have hs2' : 0 < s₂' := Real.sqrt_pos.mpr (by positivity)
    have h1 : s₁' ≤ K * s₁ := by
      have : 4 / s₁ ≤ (K : ℝ) * (4 / s₁') := hpole1
      have h' : 4 * s₁' ≤ (K : ℝ) * 4 * s₁ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs1.le) hs1'.le
        field_simp at this ⊢
        linarith
      linarith
    have h2 : s₂' ≤ K * s₂ := by
      have : 4 / s₂ ≤ (K : ℝ) * (4 / s₂') := hpole2
      have h' : 4 * s₂' ≤ (K : ℝ) * 4 * s₂ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hs2.le) hs2'.le
        field_simp at this ⊢
        linarith
      linarith
    have h3 : 4 * dist u₁' u₂' * (s₁ * s₂) ≤ (K : ℝ) * (4 * dist u₁ u₂) * (s₁' * s₂') := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdist_g (mul_pos hs1' hs2').le) (mul_pos hs1 hs2).le
      field_simp at hmul ⊢
      linarith
    have h4 : s₁' * s₂' ≤ ((K : ℝ) * s₁) * ((K : ℝ) * s₂) :=
      mul_le_mul h1 h2 hs2'.le (mul_nonneg hK_nonneg hs1.le)
    have h5 : 4 * dist u₁' u₂' * (s₁ * s₂) ≤
        ((K : ℝ) ^ 3 * dist u₁ u₂) * (4 * (s₁ * s₂)) := by
      have hnonneg : 0 ≤ (K : ℝ) * (4 * dist u₁ u₂) := by positivity
      have hstep := mul_le_mul_of_nonneg_left h4 hnonneg
      linarith
    have hpos4 : 0 < 4 * (s₁ * s₂) := by positivity
    push_cast
    nlinarith
  have hfv' : f.symm v = v := by rw [Equiv.symm_apply_eq]; exact hfv.symm
  refine ⟨K ^ 3, hlip_dir f hfv hf1 hf2, ?_⟩
  exact hlip_dir f.symm hfv' hf2 hf1

private lemma isBiLipschitz_eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (hlip : IsBiLipschitz F) : IsBiLipschitz (eucToSph v F) := by
  rcases hlip with ⟨L, hF1, hF2⟩
  have hlip_dir : ∀ (G : Equiv.Perm (Euc n)),
      LipschitzWith L G → LipschitzWith L G.symm →
      ∃ C : NNReal, LipschitzWith C (eucToSph v G) := by
    intro G hG1 hG2
    set M := ‖G 0‖ + ‖G.symm 0‖ + 1
    have hMpos : 0 < M := by positivity
    set c : ℝ := Real.sqrt (2 * ((L : ℝ) + 1) ^ 2 + 2 * M ^ 2 + 1)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_ge1 : 1 ≤ c := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hratio : ∀ u : Euc n,
        Real.sqrt (‖u‖ ^ 2 + 4) ≤ c * Real.sqrt (‖G u‖ ^ 2 + 4) := by
      intro u
      have hu : ‖u‖ ≤ (L : ℝ) * ‖G u‖ + M := by
        have h1 : dist u (G.symm 0) ≤ (L : ℝ) * dist (G u) 0 := by
          simpa using hG2.dist_le_mul (G u) 0
        rw [dist_eq_norm, dist_zero_right] at h1
        have h2 := norm_le_insert' u (G.symm 0)
        linarith [norm_nonneg (G 0)]
      have hsq : ‖u‖ ^ 2 + 4 ≤ c ^ 2 * (‖G u‖ ^ 2 + 4) := by
        rw [Real.sq_sqrt (by positivity)]
        have h1 : ‖u‖ ^ 2 ≤ ((L : ℝ) * ‖G u‖ + M) ^ 2 := by
          nlinarith [norm_nonneg u]
        have h2 : ((L : ℝ) * ‖G u‖ + M) ^ 2 ≤ 2 * ((L : ℝ) * ‖G u‖) ^ 2 + 2 * M ^ 2 := by
          nlinarith [sq_nonneg ((L : ℝ) * ‖G u‖ - M)]
        have hL : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith [L.coe_nonneg]
        nlinarith [sq_nonneg ‖G u‖]
      have h := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hc_pos.le] at h
      exact h
    set C : NNReal := Real.toNNReal (((L : ℝ) + 1) * c ^ 2)
    have hC_coe : (C : ℝ) = ((L : ℝ) + 1) * c ^ 2 := Real.coe_toNNReal _ (by positivity)
    refine ⟨C, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    rw [hC_coe]
    by_cases hx : x = v
    · rw [hx]
      by_cases hy : y = v
      · rw [hy]; simp
      · set u := stereoChart v y
        have hy_eq : (stereoChart v).symm u = y := stereo_left_inv_of_ne v hy
        rw [← hy_eq, eucToSph_pole, eucToSph_symm_apply, dist_comm v _, dist_comm v _,
          stereo_dist_pole, stereo_dist_pole]
        have hr := hratio u
        have hs1 : 0 < Real.sqrt (‖u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have hs2 : 0 < Real.sqrt (‖G u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have h1 : 4 / Real.sqrt (‖G u‖ ^ 2 + 4) ≤ c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by
          calc 4 / Real.sqrt (‖G u‖ ^ 2 + 4)
              = (4 * Real.sqrt (‖u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) := by
                field_simp
            _ ≤ (c * 4 * Real.sqrt (‖G u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) :=
                div_le_div_of_nonneg_right (by linarith) (mul_pos hs2 hs1).le
            _ = c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by field_simp
        have h2 : c ≤ ((L : ℝ) + 1) * c ^ 2 := by nlinarith [L.coe_nonneg]
        have h3 : 0 ≤ 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by positivity
        nlinarith
    · by_cases hy : y = v
      · rw [hy]
        set u := stereoChart v x
        have hx_eq : (stereoChart v).symm u = x := stereo_left_inv_of_ne v hx
        rw [← hx_eq, eucToSph_pole, eucToSph_symm_apply, stereo_dist_pole, stereo_dist_pole]
        have hr := hratio u
        have hs1 : 0 < Real.sqrt (‖u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have hs2 : 0 < Real.sqrt (‖G u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
        have h1 : 4 / Real.sqrt (‖G u‖ ^ 2 + 4) ≤ c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by
          calc 4 / Real.sqrt (‖G u‖ ^ 2 + 4)
              = (4 * Real.sqrt (‖u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) := by
                field_simp
            _ ≤ (c * 4 * Real.sqrt (‖G u‖ ^ 2 + 4)) / (Real.sqrt (‖G u‖ ^ 2 + 4) * Real.sqrt (‖u‖ ^ 2 + 4)) :=
                div_le_div_of_nonneg_right (by linarith) (mul_pos hs2 hs1).le
            _ = c * (4 / Real.sqrt (‖u‖ ^ 2 + 4)) := by field_simp
        have h2 : c ≤ ((L : ℝ) + 1) * c ^ 2 := by nlinarith [L.coe_nonneg]
        have h3 : 0 ≤ 4 / Real.sqrt (‖u‖ ^ 2 + 4) := by positivity
        nlinarith
      · set u₁ := stereoChart v x
        set u₂ := stereoChart v y
        have hx_eq : (stereoChart v).symm u₁ = x := stereo_left_inv_of_ne v hx
        have hy_eq : (stereoChart v).symm u₂ = y := stereo_left_inv_of_ne v hy
        rw [← hx_eq, ← hy_eq, eucToSph_symm_apply, eucToSph_symm_apply,
          stereo_dist_points, stereo_dist_points]
        have hG := hG1.dist_le_mul u₁ u₂
        have hr1 := hratio u₁
        have hr2 := hratio u₂
        set s₁ := Real.sqrt (‖u₁‖ ^ 2 + 4)
        set s₂ := Real.sqrt (‖u₂‖ ^ 2 + 4)
        set s₁' := Real.sqrt (‖G u₁‖ ^ 2 + 4)
        set s₂' := Real.sqrt (‖G u₂‖ ^ 2 + 4)
        have hs1 : 0 < s₁ := Real.sqrt_pos.mpr (by positivity)
        have hs2 : 0 < s₂ := Real.sqrt_pos.mpr (by positivity)
        have hs1' : 0 < s₁' := Real.sqrt_pos.mpr (by positivity)
        have hs2' : 0 < s₂' := Real.sqrt_pos.mpr (by positivity)
        have hprod : s₁ * s₂ ≤ c ^ 2 * (s₁' * s₂') := by
          have := mul_le_mul hr1 hr2 hs2.le (by positivity)
          linarith
        rw [div_le_iff₀ (mul_pos hs1' hs2')]
        have hkey : 4 * dist (G u₁) (G u₂) * (s₁ * s₂) ≤
            ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂) * (s₁' * s₂') := by
          have hstep1 : 4 * dist (G u₁) (G u₂) ≤ ((L : ℝ) + 1) * (4 * dist u₁ u₂) := by
            nlinarith [dist_nonneg (x := u₁) (y := u₂)]
          have hstep2 : 4 * dist (G u₁) (G u₂) * (s₁ * s₂) ≤
              (((L : ℝ) + 1) * (4 * dist u₁ u₂)) * (c ^ 2 * (s₁' * s₂')) :=
            mul_le_mul hstep1 hprod (mul_pos hs1 hs2).le (by positivity)
          linarith
        have hstep : 4 * dist (G u₁) (G u₂) ≤
            ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂) * (s₁' * s₂') / (s₁ * s₂) :=
          (le_div_iff₀ (mul_pos hs1 hs2)).mpr hkey
        have heq : ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂ / (s₁ * s₂)) * (s₁' * s₂') =
            ((L : ℝ) + 1) * c ^ 2 * (4 * dist u₁ u₂) * (s₁' * s₂') / (s₁ * s₂) := by ring
        linarith
  rcases hlip_dir F hF1 hF2 with ⟨C1, hC1⟩
  rcases hlip_dir F.symm hF2 hF1 with ⟨C2, hC2⟩
  refine ⟨max C1 C2, hC1.weaken (le_max_left _ _), ?_⟩
  rw [eucToSph_inv]
  exact hC2.weaken (le_max_right _ _)

private lemma fixesOpen_eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (hF : FixesOpen F) : FixesOpen (eucToSph v F) := by
  rcases hF with ⟨U, hU, ⟨u, hu⟩, hfix⟩
  refine ⟨(stereoChart v).symm '' U, ?_, ⟨(stereoChart v).symm u, u, hu, rfl⟩, ?_⟩
  · have hopen : IsOpen ((stereoChart v).source ∩ (stereoChart v) ⁻¹' U) :=
      (stereoChart v).continuousOn_toFun.isOpen_inter_preimage (stereoChart v).open_source hU
    convert hopen using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(stereoChart v).map_target (by rw [stereoChart_target]; trivial),
        by simpa [stereo_right_inv_all] using hy⟩
    · rintro ⟨hx, hux⟩
      refine ⟨stereoChart v x, hux, (stereoChart v).left_inv hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [eucToSph_symm_apply, hfix y hy]

private lemma list_map_eucToSph_prod {n : ℕ} (v : Sph n) (l : List (Equiv.Perm (Euc n))) :
    (l.map (eucToSph v)).prod = eucToSph v l.prod := by
  induction l with
  | nil => simp [eucToSph_one]
  | cons a t ih => simp [eucToSph_mul, ih]

private lemma lipStable_eucToSph {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (hF : LipStable F) : LipStable (eucToSph v F) := by
  rcases hF with ⟨l, hl, rfl⟩
  refine ⟨l.map (eucToSph v), ?_, list_map_eucToSph_prod v l⟩
  intro g hg
  rcases List.mem_map.mp hg with ⟨G, hG, rfl⟩
  exact ⟨isBiLipschitz_eucToSph v G (hl G hG).1, fixesOpen_eucToSph v G (hl G hG).2⟩

/-! Section 4: Radial-cutoff Banach contraction push, sphere transitivity, and TopStable descent -/

private noncomputable def pushMap {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ)
    (hw : ‖w‖ ≤ δ / 2) : Equiv.Perm (Euc n) :=
  let g : Euc n → Euc n := fun z => max 0 (1 - ‖z - u‖ / δ) • w
  have hg_lip : LipschitzWith (1 / 2 : NNReal) g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [g, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_div,
      NNReal.coe_one, NNReal.coe_ofNat]
    have h1 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤
        |(1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ)| := abs_max_zero_sub_le _ _
    have h2 : |(1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ)| = |‖z₂ - u‖ - ‖z₁ - u‖| / δ := by
      have : (1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ) = (‖z₂ - u‖ - ‖z₁ - u‖) / δ := by ring
      rw [this, abs_div, abs_of_pos hδ]
    have h3 : |‖z₂ - u‖ - ‖z₁ - u‖| ≤ ‖z₁ - z₂‖ := by
      have := abs_norm_sub_norm_le (z₂ - u) (z₁ - u)
      have heq : (z₂ - u) - (z₁ - u) = -(z₁ - z₂) := by abel
      rw [heq, norm_neg] at this
      exact this
    have h4 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤ ‖z₁ - z₂‖ / δ := by
      calc |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)|
          ≤ |‖z₂ - u‖ - ‖z₁ - u‖| / δ := by linarith
        _ ≤ ‖z₁ - z₂‖ / δ := div_le_div_of_nonneg_right h3 hδ.le
    calc |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| * ‖w‖
        ≤ (‖z₁ - z₂‖ / δ) * ‖w‖ := mul_le_mul_of_nonneg_right h4 (norm_nonneg w)
      _ ≤ (‖z₁ - z₂‖ / δ) * (δ / 2) := mul_le_mul_of_nonneg_left hw (div_nonneg (norm_nonneg _) hδ.le)
      _ = 1 / 2 * ‖z₁ - z₂‖ := by field_simp
  have hcontr : ∀ y : Euc n, ContractingWith (1 / 2 : NNReal) (fun z => y - g z) := by
    intro y
    refine ⟨by norm_num, ?_⟩
    rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simpa [dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev] using hg_lip.dist_le_mul z₁ z₂
  { toFun := fun z => z + g z
    invFun := fun y => (hcontr y).fixedPoint (fun z => y - g z)
    left_inv := fun z => by
      dsimp only
      have hfix : Function.IsFixedPt (fun z' => (z + g z) - g z') z := by
        change (z + g z) - g z = z; abel
      exact ((hcontr (z + g z)).fixedPoint_unique hfix).symm
    right_inv := fun y => by
      dsimp only
      set z := (hcontr y).fixedPoint (fun z => y - g z)
      have hfix : y - g z = z := (hcontr y).fixedPoint_isFixedPt
      calc z + g z = (y - g z) + g z := by rw [hfix]
        _ = y := sub_add_cancel y (g z) }

private lemma pushMap_apply {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2)
    (z : Euc n) :
    pushMap u w δ hδ hw z = z + max 0 (1 - ‖z - u‖ / δ) • w := rfl

private lemma pushMap_center {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2) :
    pushMap u w δ hδ hw u = u + w := by
  simp [pushMap_apply]

private lemma pushMap_fix_outside {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2)
    {z : Euc n} (hz : δ ≤ ‖z - u‖) : pushMap u w δ hδ hw z = z := by
  rw [pushMap_apply]
  have h1 : 1 - ‖z - u‖ / δ ≤ 0 := by
    have : 1 ≤ ‖z - u‖ / δ := (one_le_div hδ).mpr hz
    linarith
  simp [max_eq_left h1]

private lemma isBiLipschitz_pushMap {n : ℕ} (u w : Euc n) (δ : ℝ) (hδ : 0 < δ) (hw : ‖w‖ ≤ δ / 2) :
    IsBiLipschitz (pushMap u w δ hδ hw) := by
  have hg : ∀ z₁ z₂ : Euc n,
      ‖max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w‖ ≤
        (1 / 2) * ‖z₁ - z₂‖ := by
    intro z₁ z₂
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    have h1 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤
        |‖z₂ - u‖ - ‖z₁ - u‖| / δ := by
      have ha := abs_max_zero_sub_le (1 - ‖z₁ - u‖ / δ) (1 - ‖z₂ - u‖ / δ)
      have hb : (1 - ‖z₁ - u‖ / δ) - (1 - ‖z₂ - u‖ / δ) = (‖z₂ - u‖ - ‖z₁ - u‖) / δ := by ring
      rw [hb, abs_div, abs_of_pos hδ] at ha
      exact ha
    have h2 : |‖z₂ - u‖ - ‖z₁ - u‖| ≤ ‖z₁ - z₂‖ := by
      have := abs_norm_sub_norm_le (z₂ - u) (z₁ - u)
      have heq : (z₂ - u) - (z₁ - u) = -(z₁ - z₂) := by abel
      rw [heq, norm_neg] at this
      exact this
    have h3 : |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| ≤ ‖z₁ - z₂‖ / δ :=
      le_trans h1 (div_le_div_of_nonneg_right h2 hδ.le)
    calc |max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) - max 0 (1 - ‖z₂ - u‖ / δ)| * ‖w‖
        ≤ (‖z₁ - z₂‖ / δ) * ‖w‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg w)
      _ ≤ (‖z₁ - z₂‖ / δ) * (δ / 2) := mul_le_mul_of_nonneg_left hw (div_nonneg (norm_nonneg _) hδ.le)
      _ = 1 / 2 * ‖z₁ - z₂‖ := by field_simp
  refine ⟨2, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro z₁ z₂
    simp only [pushMap_apply, dist_eq_norm, NNReal.coe_ofNat]
    have hadd : (z₁ + max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w) -
        (z₂ + max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w) =
        (z₁ - z₂) + (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w) := by
      abel
    rw [hadd]
    have htr := norm_add_le (z₁ - z₂)
      (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w)
    linarith [hg z₁ z₂, norm_nonneg (z₁ - z₂)]
  · rw [lipschitzWith_iff_dist_le_mul]
    intro y₁ y₂
    set z₁ := (pushMap u w δ hδ hw).symm y₁
    set z₂ := (pushMap u w δ hδ hw).symm y₂
    have hy1 : pushMap u w δ hδ hw z₁ = y₁ := (pushMap u w δ hδ hw).apply_symm_apply y₁
    have hy2 : pushMap u w δ hδ hw z₂ = y₂ := (pushMap u w δ hδ hw).apply_symm_apply y₂
    rw [← hy1, ← hy2]
    simp only [pushMap_apply, dist_eq_norm, NNReal.coe_ofNat]
    have hsub : z₁ - z₂ =
        ((z₁ + max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w) - (z₂ + max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w)) -
        (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w) := by abel
    have htr := norm_sub_le
      ((z₁ + max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w) - (z₂ + max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w))
      (max (0 : ℝ) (1 - ‖z₁ - u‖ / δ) • w - max (0 : ℝ) (1 - ‖z₂ - u‖ / δ) • w)
    rw [← hsub] at htr
    linarith [hg z₁ z₂]

private lemma eucToSph_fix_ball_of_fix_large {n : ℕ} (v : Sph n) (F : Equiv.Perm (Euc n))
    (R : ℝ) (hR : 0 ≤ R) (hfix : ∀ u : Euc n, R ≤ ‖u‖ → F u = u) :
    ∀ x ∈ Metric.ball v (4 / Real.sqrt (R ^ 2 + 4)), eucToSph v F x = x := by
  intro x hx
  by_cases hxv : x = v
  · rw [hxv]; exact eucToSph_pole v F
  · set u := stereoChart v x
    have hx_eq : (stereoChart v).symm u = x := stereo_left_inv_of_ne v hxv
    rw [← hx_eq, eucToSph_symm_apply]
    have hdist : dist ((stereoChart v).symm u) v < 4 / Real.sqrt (R ^ 2 + 4) := by
      simpa [hx_eq] using hx
    rw [stereo_dist_pole v u] at hdist
    have hs1 : 0 < Real.sqrt (‖u‖ ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (R ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
    have hsq : R ^ 2 + 4 < ‖u‖ ^ 2 + 4 := by
      have hlt : Real.sqrt (R ^ 2 + 4) < Real.sqrt (‖u‖ ^ 2 + 4) := by
        have := (div_lt_div_iff₀ hs1 hs2).mp hdist
        linarith
      have h2 := Real.lt_sqrt (by positivity) |>.mp hlt
      rw [Real.sq_sqrt (by positivity)] at h2
      exact h2
    have hRu : R ≤ ‖u‖ := by nlinarith [norm_nonneg u]
    rw [hfix u hRu]

private lemma sphere_exists_third {n : ℕ} (hn : 1 ≤ n) (x y : Sph n) :
    ∃ p : Sph n, p ≠ x ∧ p ≠ y := by
  have hinf : Set.Infinite (Set.univ : Set (Sph n)) := by
    have hinfE : Infinite (Euc n) := by
      let f : ℝ → Euc n := fun t => t • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
      refine Infinite.of_injective f ?_
      intro a b hab
      have h0 := congrArg (fun v : Euc n => v ⟨0, by omega⟩) hab
      simpa [f] using h0
    set v0 : Sph n := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    have hinj : Function.Injective (stereoChart v0).symm := by
      intro a b hab
      have := congrArg (stereoChart v0) hab
      simpa [stereo_right_inv_all] using this
    exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ hinj)
  have hdiff : ((Set.univ : Set (Sph n)) \ ({x, y} : Set (Sph n))).Nonempty :=
    (hinf.sdiff (Set.toFinite ({x, y} : Set (Sph n)))).nonempty
  rcases hdiff with ⟨p, -, hp⟩
  exact ⟨p, fun h => hp (Or.inl h), fun h => hp (Or.inr h)⟩

private lemma sphere_transitivity {n : ℕ} (hn : 1 ≤ n) (x y : Sph n) :
    ∃ r : Equiv.Perm (Sph n), IsBiLipschitz r ∧ FixesOpen r ∧ r x = y := by
  rcases sphere_exists_third hn x y with ⟨p, hpx, hpy⟩
  set u := stereoChart p x
  set v := stereoChart p y
  set δ : ℝ := 2 * ‖v - u‖ + 1
  have hδ : 0 < δ := by positivity
  have hw : ‖v - u‖ ≤ δ / 2 := by linarith [norm_nonneg (v - u)]
  set T := pushMap u (v - u) δ hδ hw
  set r := eucToSph p T
  refine ⟨r, isBiLipschitz_eucToSph p T (isBiLipschitz_pushMap u (v - u) δ hδ hw), ?_, ?_⟩
  · set R : ℝ := ‖u‖ + δ
    have hR : 0 ≤ R := by positivity
    have hrad : 0 < 4 / Real.sqrt (R ^ 2 + 4) := by positivity
    refine ⟨Metric.ball p (4 / Real.sqrt (R ^ 2 + 4)), Metric.isOpen_ball,
      ⟨p, Metric.mem_ball_self hrad⟩, ?_⟩
    exact eucToSph_fix_ball_of_fix_large p T R hR fun z hz =>
      pushMap_fix_outside u (v - u) δ hδ hw (by linarith [norm_le_insert' z u])
  · have hx_eq : (stereoChart p).symm u = x := stereo_left_inv_of_ne p hpx.symm
    have hy_eq : (stereoChart p).symm v = y := stereo_left_inv_of_ne p hpy.symm
    rw [← hx_eq, ← hy_eq]
    change eucToSph p T ((stereoChart p).symm u) = (stereoChart p).symm v
    rw [eucToSph_symm_apply, pushMap_center, add_sub_cancel]

private lemma push_segment_avoid {n : ℕ} (a b c : Euc n) (ε : ℝ) (hε : 0 < ε)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ε ≤ dist ((1 - t) • a + t • b) c) :
    ∃ (T : Equiv.Perm (Euc n)) (R : ℝ), 0 ≤ R ∧ IsBiLipschitz T ∧ T a = b ∧
      (∀ z ∈ Metric.ball c (ε / 2), T z = z) ∧ (∀ z : Euc n, R ≤ ‖z‖ → T z = z) := by
  set m : ℕ := Nat.ceil (4 * ‖b - a‖ / ε) + 1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm_ge : 4 * ‖b - a‖ / ε ≤ m := by
    have := Nat.le_ceil (4 * ‖b - a‖ / ε)
    push_cast [m]
    linarith
  set w : Euc n := ((m : ℝ)⁻¹) • (b - a)
  have hw_norm : ‖w‖ ≤ (ε / 2) / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm_pos)]
    have h1 : 4 * ‖b - a‖ ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
    rw [inv_mul_le_iff₀ hm_pos]
    linarith
  set R : ℝ := max ‖a‖ ‖b‖ + ε
  have hR : 0 ≤ R := by positivity
  have hstep : ∀ k : ℕ, k ≤ m →
      ∃ T : Equiv.Perm (Euc n), IsBiLipschitz T ∧
        T a = (1 - (k : ℝ) / m) • a + ((k : ℝ) / m) • b ∧
        (∀ z ∈ Metric.ball c (ε / 2), T z = z) ∧
        (∀ z : Euc n, R ≤ ‖z‖ → T z = z) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨1, isBiLipschitz_one, by simp, fun _ _ => rfl, fun _ _ => rfl⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨T₀, hT0_lip, hT0_a, hT0_c, hT0_R⟩
      set t : ℝ := (k : ℝ) / m
      have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := by
        constructor
        · positivity
        · exact (div_le_one hm_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hk)
      set u : Euc n := (1 - t) • a + t • b
      set P : Equiv.Perm (Euc n) := pushMap u w (ε / 2) (by linarith) hw_norm
      refine ⟨P * T₀, isBiLipschitz_mul (isBiLipschitz_pushMap u w (ε / 2) (by linarith) hw_norm) hT0_lip, ?_, ?_, ?_⟩
      · change P (T₀ a) = _
        rw [hT0_a, pushMap_center]
        have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
        simp only [u, w, t, Nat.cast_add, Nat.cast_one]
        rw [smul_sub, sub_smul, one_smul, sub_smul, one_smul]
        module
      · intro z hz
        change P (T₀ z) = z
        rw [hT0_c z hz]
        apply pushMap_fix_outside
        have huc : ε ≤ dist u c := hseg t ht_mem
        have hzc : dist z c < ε / 2 := hz
        have htr : dist u c ≤ dist u z + dist z c := dist_triangle u z c
        rw [dist_comm u z] at htr
        have hzu : ε / 2 ≤ dist z u := by linarith
        rwa [dist_eq_norm] at hzu
      · intro z hz
        change P (T₀ z) = z
        rw [hT0_R z hz]
        apply pushMap_fix_outside
        have hu_norm : ‖u‖ ≤ max ‖a‖ ‖b‖ := by
          have h1 : ‖u‖ ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (by linarith [ht_mem.2]), abs_of_nonneg ht_mem.1] at h1
          have ha : ‖a‖ ≤ max ‖a‖ ‖b‖ := le_max_left _ _
          have hb : ‖b‖ ≤ max ‖a‖ ‖b‖ := le_max_right _ _
          nlinarith [ht_mem.1, ht_mem.2]
        linarith [norm_le_insert' z u]
  rcases hstep m (le_refl m) with ⟨T, hT_lip, hT_a, hT_c, hT_R⟩
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  rw [div_self hm_ne, sub_self, zero_smul, zero_add, one_smul] at hT_a
  exact ⟨T, R, hR, hT_lip, hT_a, hT_c, hT_R⟩

private lemma exists_avoiding_midpoint {n : ℕ} (hn : 2 ≤ n) (a b c : Euc n)
    (hca : c ≠ a) (hcb : c ≠ b) :
    ∃ m : Euc n, (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • m ≠ c) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • m + t • b ≠ c) := by
  by_cases hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ c
  · refine ⟨a, ?_, hseg⟩
    intro t _
    have : (1 - t) • a + t • a = a := by module
    rw [this]
    exact hca.symm
  · push Not at hseg
    rcases hseg with ⟨t₀, ht₀, hc_eq⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    set d := b - a
    have hv_ex : ∃ v : Euc n, v ≠ 0 ∧ ⟪d, v⟫_ℝ = 0 := by
      by_cases h01 : d i0 = 0 ∧ d i1 = 0
      · refine ⟨EuclideanSpace.single i0 (1 : ℝ), ?_, ?_⟩
        · intro h; have := congrArg (fun x : Euc n => x i0) h; simp at this
        · rw [PiLp.inner_apply]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i = i0
          · subst hi; simp [h01.1]
          · simp [hi]
      · refine ⟨(d i1) • EuclideanSpace.single i0 (1 : ℝ) -
            (d i0) • EuclideanSpace.single i1 (1 : ℝ), ?_, ?_⟩
        · intro h
          have c0 := congrArg (fun x : Euc n => x i0) h
          have c1 := congrArg (fun x : Euc n => x i1) h
          simp [hi01, hi01.symm] at c0 c1
          exact h01 ⟨c1, c0⟩
        · rw [inner_sub_right, inner_smul_right, inner_smul_right]
          have hs : ∀ j : Fin n, ⟪d, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = d j := by
            intro j
            rw [PiLp.inner_apply, Finset.sum_eq_single j]
            · simp
            · intro i _ hij; simp [hij]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [hs i0, hs i1]; ring
    rcases hv_ex with ⟨v, hv_ne, hdv⟩
    refine ⟨c + v, ?_, ?_⟩
    · intro t _ h
      have h1 : (1 - t) • (a - c) + t • v = 0 := by
        have : (1 - t) • a + t • (c + v) - c = (1 - t) • (a - c) + t • v := by module
        rw [← this, h, sub_self]
      have hac : a - c = (-t₀) • d := by
        rw [← hc_eq]; simp only [d]; module
      have hinner : ⟪(1 - t) • (a - c) + t • v, v⟫_ℝ = 0 := by rw [h1, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, hac, inner_smul_left, hdv] at hinner
      simp only [RCLike.conj_to_real, mul_zero, zero_add] at hinner
      have hv2 : ⟪v, v⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      have ht : t = 0 := (mul_eq_zero.mp hinner).resolve_right hv2
      rw [ht] at h
      simp at h
      exact hca h.symm
    · intro t _ h
      have h1 : (1 - t) • v + t • (b - c) = 0 := by
        have : (1 - t) • (c + v) + t • b - c = (1 - t) • v + t • (b - c) := by module
        rw [← this, h, sub_self]
      have hbc : b - c = (1 - t₀) • d := by
        rw [← hc_eq]; simp only [d]; module
      have hinner : ⟪(1 - t) • v + t • (b - c), v⟫_ℝ = 0 := by rw [h1, inner_zero_left]
      rw [inner_add_left, inner_smul_left, inner_smul_left, hbc, inner_smul_left, hdv] at hinner
      simp only [RCLike.conj_to_real, mul_zero, add_zero] at hinner
      have hv2 : ⟪v, v⟫_ℝ ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
      have ht : 1 - t = 0 := (mul_eq_zero.mp hinner).resolve_right hv2
      have ht1 : t = 1 := by linarith
      rw [ht1] at h
      simp at h
      exact hcb h.symm

private lemma seg_min_dist_pos {n : ℕ} (a b c : Euc n)
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ε ≤ dist ((1 - t) • a + t • b) c := by
  let φ : ℝ → ℝ := fun t => dist ((1 - t) • a + t • b) c
  have hcont : Continuous φ := by
    refine Continuous.dist ?_ continuous_const
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  rcases isCompact_Icc.exists_isMinOn hne hcont.continuousOn with ⟨t₀, ht₀, hmin⟩
  refine ⟨φ t₀, dist_pos.mpr (hseg t₀ ht₀), fun t ht => hmin ht⟩

private lemma sphere_push_fixing_two_opens {n : ℕ} (hn : 2 ≤ n)
    (a b : Sph n) {U₁ U₂ : Set (Sph n)}
    (hU1 : IsOpen U₁) (hne1 : U₁.Nonempty) (hU2 : IsOpen U₂) (hne2 : U₂.Nonempty) :
    ∃ r : Equiv.Perm (Sph n), IsBiLipschitz r ∧ r a = b ∧
      (∃ W₁ : Set (Sph n), IsOpen W₁ ∧ W₁.Nonempty ∧ W₁ ⊆ U₁ ∧ ∀ x ∈ W₁, r x = x) ∧
      (∃ W₂ : Set (Sph n), IsOpen W₂ ∧ W₂.Nonempty ∧ W₂ ⊆ U₂ ∧ ∀ x ∈ W₂, r x = x) := by
  by_cases hab : a = b
  · rw [hab]
    exact ⟨1, isBiLipschitz_one, rfl, ⟨U₁, hU1, hne1, subset_rfl, fun _ _ => rfl⟩,
      ⟨U₂, hU2, hne2, subset_rfl, fun _ _ => rfl⟩⟩
  have open_inf : ∀ {U : Set (Sph n)}, IsOpen U → U.Nonempty → ∃ q ∈ U, q ≠ a ∧ q ≠ b := by
    intro U hU ⟨x₀, hx₀⟩
    rcases sphere_exists_third (by omega : 1 ≤ n) x₀ a with ⟨p, hpx, _⟩
    have hU' : IsOpen ((stereoChart p).symm ⁻¹' U) :=
      hU.preimage ((stereoChart p).continuousOn_invFun.comp_continuous continuous_id
        (fun _ => by rw [stereoChart_target]; trivial))
    set u₀ := stereoChart p x₀
    have hu₀ : u₀ ∈ (stereoChart p).symm ⁻¹' U := by
      change (stereoChart p).symm u₀ ∈ U
      rwa [stereo_left_inv_of_ne p hpx.symm]
    rcases Metric.isOpen_iff.mp hU' u₀ hu₀ with ⟨ρ, hρ, hball⟩
    let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let pts : Fin 3 → Euc n := fun k => u₀ + ((k : ℝ) * ρ / 4) • e0
    have hpts_mem : ∀ k : Fin 3, (stereoChart p).symm (pts k) ∈ U := by
      intro k
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      simp only [pts, add_sub_cancel_left, norm_smul, he0, mul_one, Real.norm_eq_abs]
      have hk : (k : ℝ) ≤ 2 := by fin_cases k <;> norm_num
      have hnn : 0 ≤ (k : ℝ) * ρ / 4 := by positivity
      rw [abs_of_nonneg hnn]
      nlinarith
    have hpts_inj : Function.Injective (fun k : Fin 3 => (stereoChart p).symm (pts k)) := by
      intro k₁ k₂ h
      have h1 : pts k₁ = pts k₂ := by
        have := congrArg (stereoChart p) h
        simpa [stereo_right_inv_all] using this
      have h2 := congrArg (fun z : Euc n => (z - u₀) ⟨0, by omega⟩) h1
      simp [pts, e0] at h2
      have h3 : (k₁ : ℕ) = (k₂ : ℕ) := by
        have := h2.resolve_right hρ.ne'
        exact_mod_cast this
      exact Fin.ext h3
    by_contra hnone
    push Not at hnone
    have h01 : (stereoChart p).symm (pts 0) = a ∨ (stereoChart p).symm (pts 0) = b := by
      by_cases ha : (stereoChart p).symm (pts 0) = a
      · exact Or.inl ha
      · exact Or.inr (hnone _ (hpts_mem 0) ha)
    have h11 : (stereoChart p).symm (pts 1) = a ∨ (stereoChart p).symm (pts 1) = b := by
      by_cases ha : (stereoChart p).symm (pts 1) = a
      · exact Or.inl ha
      · exact Or.inr (hnone _ (hpts_mem 1) ha)
    have h21 : (stereoChart p).symm (pts 2) = a ∨ (stereoChart p).symm (pts 2) = b := by
      by_cases ha : (stereoChart p).symm (pts 2) = a
      · exact Or.inl ha
      · exact Or.inr (hnone _ (hpts_mem 2) ha)
    rcases h01 with h0 | h0 <;> rcases h11 with h1 | h1 <;> rcases h21 with h2 | h2
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h1.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h1.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h2.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
    · exact absurd (hpts_inj (h0.trans h1.symm)) (by decide)
  rcases open_inf hU1 hne1 with ⟨q₁, hq1, hq1a, hq1b⟩
  rcases open_inf hU2 hne2 with ⟨q₂, hq2, hq2a, hq2b⟩
  set ua := stereoChart q₁ a
  set ub := stereoChart q₁ b
  have ha_eq : (stereoChart q₁).symm ua = a := stereo_left_inv_of_ne q₁ hq1a.symm
  have hb_eq : (stereoChart q₁).symm ub = b := stereo_left_inv_of_ne q₁ hq1b.symm
  by_cases hq12 : q₂ = q₁
  · set δ : ℝ := 2 * ‖ub - ua‖ + 1
    have hδ : 0 < δ := by positivity
    have hw : ‖ub - ua‖ ≤ δ / 2 := by linarith [norm_nonneg (ub - ua)]
    set T := pushMap ua (ub - ua) δ hδ hw
    set r := eucToSph q₁ T
    set R : ℝ := ‖ua‖ + δ
    have hR : 0 ≤ R := by positivity
    have hrad : 0 < 4 / Real.sqrt (R ^ 2 + 4) := by positivity
    have hfixB : ∀ x ∈ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), r x = x :=
      eucToSph_fix_ball_of_fix_large q₁ T R hR fun z hz =>
        pushMap_fix_outside ua (ub - ua) δ hδ hw (by linarith [norm_le_insert' z ua])
    refine ⟨r, isBiLipschitz_eucToSph q₁ T (isBiLipschitz_pushMap ua (ub - ua) δ hδ hw), ?_, ?_, ?_⟩
    · rw [← ha_eq, ← hb_eq]
      change eucToSph q₁ T ((stereoChart q₁).symm ua) = (stereoChart q₁).symm ub
      rw [eucToSph_symm_apply, pushMap_center, add_sub_cancel]
    · exact ⟨U₁ ∩ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), hU1.inter Metric.isOpen_ball,
        ⟨q₁, hq1, Metric.mem_ball_self hrad⟩, Set.inter_subset_left, fun x hx => hfixB x hx.2⟩
    · exact ⟨U₂ ∩ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), hU2.inter Metric.isOpen_ball,
        ⟨q₁, by rwa [← hq12], Metric.mem_ball_self hrad⟩, Set.inter_subset_left, fun x hx => hfixB x hx.2⟩
  · set uc := stereoChart q₁ q₂
    have hq2_eq : (stereoChart q₁).symm uc = q₂ := stereo_left_inv_of_ne q₁ hq12
    have hca : uc ≠ ua := fun h => hq2a (by rw [← hq2_eq, ← ha_eq, h])
    have hcb : uc ≠ ub := fun h => hq2b (by rw [← hq2_eq, ← hb_eq, h])
    rcases exists_avoiding_midpoint hn ua ub uc hca hcb with ⟨um, hseg1, hseg2⟩
    rcases seg_min_dist_pos ua um uc hseg1 with ⟨ε₁, hε1, hmin1⟩
    rcases seg_min_dist_pos um ub uc hseg2 with ⟨ε₂, hε2, hmin2⟩
    set ε : ℝ := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε1 hε2
    rcases push_segment_avoid ua um uc ε hε (fun t ht => le_trans (min_le_left _ _) (hmin1 t ht)) with
      ⟨T₁, R₁, hR1, hT1_lip, hT1_a, hT1_c, hT1_R⟩
    rcases push_segment_avoid um ub uc ε hε (fun t ht => le_trans (min_le_right _ _) (hmin2 t ht)) with
      ⟨T₂, R₂, hR2, hT2_lip, hT2_m, hT2_c, hT2_R⟩
    set T := T₂ * T₁
    set R := max R₁ R₂
    have hR : 0 ≤ R := le_trans hR1 (le_max_left _ _)
    set r := eucToSph q₁ T
    have hrad : 0 < 4 / Real.sqrt (R ^ 2 + 4) := by positivity
    have hfixB1 : ∀ x ∈ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), r x = x :=
      eucToSph_fix_ball_of_fix_large q₁ T R hR fun z hz => by
        change T₂ (T₁ z) = z
        rw [hT1_R z (le_trans (le_max_left _ _) hz), hT2_R z (le_trans (le_max_right _ _) hz)]
    have hopenW2 : IsOpen ((stereoChart q₁).symm '' Metric.ball uc (ε / 2)) := by
      have hopen : IsOpen ((stereoChart q₁).source ∩ (stereoChart q₁) ⁻¹' Metric.ball uc (ε / 2)) :=
        (stereoChart q₁).continuousOn_toFun.isOpen_inter_preimage
          (stereoChart q₁).open_source Metric.isOpen_ball
      convert hopen using 1
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(stereoChart q₁).map_target (by rw [stereoChart_target]; trivial),
          by simpa [stereo_right_inv_all] using hy⟩
      · rintro ⟨hx, hux⟩
        exact ⟨stereoChart q₁ x, hux, (stereoChart q₁).left_inv hx⟩
    refine ⟨r, isBiLipschitz_eucToSph q₁ T (isBiLipschitz_mul hT2_lip hT1_lip), ?_, ?_, ?_⟩
    · rw [← ha_eq, ← hb_eq]
      change eucToSph q₁ T ((stereoChart q₁).symm ua) = (stereoChart q₁).symm ub
      rw [eucToSph_symm_apply]
      change (stereoChart q₁).symm (T₂ (T₁ ua)) = (stereoChart q₁).symm ub
      rw [hT1_a, hT2_m]
    · exact ⟨U₁ ∩ Metric.ball q₁ (4 / Real.sqrt (R ^ 2 + 4)), hU1.inter Metric.isOpen_ball,
        ⟨q₁, hq1, Metric.mem_ball_self hrad⟩, Set.inter_subset_left, fun x hx => hfixB1 x hx.2⟩
    · refine ⟨U₂ ∩ (stereoChart q₁).symm '' Metric.ball uc (ε / 2), hU2.inter hopenW2,
        ⟨q₂, hq2, uc, Metric.mem_ball_self (by linarith), hq2_eq⟩, Set.inter_subset_left, ?_⟩
      rintro x ⟨-, y, hy, rfl⟩
      rw [eucToSph_symm_apply]
      change (stereoChart q₁).symm (T₂ (T₁ y)) = (stereoChart q₁).symm y
      rw [hT1_c y hy, hT2_c y hy]

private lemma topStable_sphToEuc_single {n : ℕ} (hn : 1 ≤ n) (p₀ : Sph n)
    (g : Equiv.Perm (Sph n)) (hgp : g p₀ = p₀) (hg_homeo : IsHomeo g) (hg_fix : FixesOpen g) :
    TopStable (sphToEuc p₀ g hgp) := by
  refine topStable_single ?_ ?_
  · constructor
    · have h1 : Continuous (fun u : Euc n => g ((stereoChart p₀).symm u)) :=
        hg_homeo.1.comp ((stereoChart p₀).continuousOn_invFun.comp_continuous continuous_id
          (fun _ => by rw [stereoChart_target]; trivial))
      exact (stereoChart p₀).continuousOn_toFun.comp_continuous h1 fun u => by
        rw [stereoChart_source]
        exact fun h => stereo_symm_ne p₀ u (g.injective (h.trans hgp.symm))
    · have hgp' : g.symm p₀ = p₀ := by rw [Equiv.symm_apply_eq]; exact hgp.symm
      have h1 : Continuous (fun u : Euc n => g.symm ((stereoChart p₀).symm u)) :=
        hg_homeo.2.comp ((stereoChart p₀).continuousOn_invFun.comp_continuous continuous_id
          (fun _ => by rw [stereoChart_target]; trivial))
      exact (stereoChart p₀).continuousOn_toFun.comp_continuous h1 fun u => by
        rw [stereoChart_source]
        exact fun h => stereo_symm_ne p₀ u (g.symm.injective (h.trans hgp'.symm))
  · rcases hg_fix with ⟨U, hU, ⟨u₀, hu₀⟩, hUfix⟩
    have hne_open : (U \ {p₀}).Nonempty := by
      by_cases hu : u₀ = p₀
      · rcases sphere_exists_third hn p₀ (-p₀) with ⟨p₁, hp1, _⟩
        have hU' : IsOpen ((stereoChart p₁).symm ⁻¹' U) :=
          hU.preimage ((stereoChart p₁).continuousOn_invFun.comp_continuous continuous_id
            (fun _ => by rw [stereoChart_target]; trivial))
        set v₀ := stereoChart p₁ p₀
        have hv₀ : v₀ ∈ (stereoChart p₁).symm ⁻¹' U := by
          change (stereoChart p₁).symm v₀ ∈ U
          rw [stereo_left_inv_of_ne p₁ hp1.symm, ← hu]
          exact hu₀
        rcases Metric.isOpen_iff.mp hU' v₀ hv₀ with ⟨ρ, hρ, hball⟩
        let e0 : Euc n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
        set v₁ := v₀ + (ρ / 2) • e0
        have hv1_mem : (stereoChart p₁).symm v₁ ∈ U := by
          apply hball
          rw [Metric.mem_ball, dist_eq_norm]
          simp [v₁, e0, norm_smul, abs_of_pos hρ]
          linarith
        have hv1_ne : (stereoChart p₁).symm v₁ ≠ p₀ := by
          intro h
          have h1 : v₁ = v₀ := by
            have := congrArg (stereoChart p₁) h
            rw [stereo_right_inv_all] at this
            exact this
          have h2 := congrArg (fun z : Euc n => (z - v₀) ⟨0, by omega⟩) h1
          simp [v₁, e0] at h2
          linarith
        exact ⟨(stereoChart p₁).symm v₁, hv1_mem, hv1_ne⟩
      · exact ⟨u₀, hu₀, hu⟩
    rcases hne_open with ⟨x₁, hx1U, hx1ne⟩
    refine ⟨(stereoChart p₀).symm ⁻¹' U,
      hU.preimage ((stereoChart p₀).continuousOn_invFun.comp_continuous continuous_id
        (fun _ => by rw [stereoChart_target]; trivial)),
      ⟨stereoChart p₀ x₁, by
        change (stereoChart p₀).symm (stereoChart p₀ x₁) ∈ U
        rwa [stereo_left_inv_of_ne p₀ hx1ne]⟩,
      fun u hu => ?_⟩
    change stereoChart p₀ (g ((stereoChart p₀).symm u)) = u
    rw [hUfix _ hu, stereo_right_inv_all]

private lemma topStable_sphToEuc {n : ℕ} (hn : 2 ≤ n) (p₀ : Sph n)
    (f : Equiv.Perm (Sph n)) (hfv : f p₀ = p₀) (htop : TopStable f) :
    TopStable (sphToEuc p₀ f hfv) := by
  rcases htop with ⟨l, hl, rfl⟩
  have hmain : ∀ (k : ℕ) (l : List (Equiv.Perm (Sph n))), l.length = k →
      (∀ g ∈ l, IsHomeo g ∧ FixesOpen g) → (hfix : l.prod p₀ = p₀) →
      TopStable (sphToEuc p₀ l.prod hfix) := by
    intro k
    induction k with
    | zero =>
      intro l hlen _ hfix
      cases l with
      | nil =>
        have : sphToEuc p₀ (1 : Equiv.Perm (Sph n)) hfix = 1 := by
          ext1 u; simp [sphToEuc, stereo_right_inv_all]
        simpa [this] using topStable_one
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro l hlen hl hfix
      cases k with
      | zero =>
        rcases l with _ | ⟨g, l'⟩
        · simp at hlen
        · have hl' : l' = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
          subst hl'
          have hg := hl g (by simp)
          have hgp : g p₀ = p₀ := by simpa using hfix
          have heq : sphToEuc p₀ ([g].prod) hfix = sphToEuc p₀ g hgp := by
            ext1 u; simp [sphToEuc]
          rw [heq]
          exact topStable_sphToEuc_single (by omega) p₀ g hgp hg.1 hg.2
      | succ k' =>
        have hsplit : ∃ (init : List (Equiv.Perm (Sph n))) (a b : Equiv.Perm (Sph n)),
            l = init ++ [a, b] := by
          rcases hrev_eq : l.reverse with _ | ⟨b, _ | ⟨a, rest⟩⟩
          · have : l.length = 0 := by rw [← List.length_reverse, hrev_eq]; rfl
            omega
          · have : l.length = 1 := by rw [← List.length_reverse, hrev_eq]; rfl
            omega
          · refine ⟨rest.reverse, a, b, ?_⟩
            have := congrArg List.reverse hrev_eq
            simpa [List.reverse_reverse, List.append_assoc] using this
        rcases hsplit with ⟨init, a, b, rfl⟩
        have ha := hl a (by simp)
        have hb := hl b (by simp)
        rcases ha.2 with ⟨Ua, hUa, hnea, hfixa⟩
        rcases hb.2 with ⟨Ub, hUb, hneb, hfixb⟩
        rcases sphere_push_fixing_two_opens hn (b p₀) p₀ hUa hnea hUb hneb with
          ⟨r, hr_lip, hrb, ⟨Wa, hWa, hneWa, hWaSub, hfixWa⟩, ⟨Wb, hWb, hneWb, hWbSub, hfixWb⟩⟩
        have hr_homeo : IsHomeo r := isHomeo_of_isBiLipschitz hr_lip
        set a' : Equiv.Perm (Sph n) := a * r⁻¹
        set b' : Equiv.Perm (Sph n) := r * b
        have hb'_p : b' p₀ = p₀ := by change r (b p₀) = p₀; exact hrb
        have hprod_eq : (init ++ [a, b]).prod = (init ++ [a']).prod * b' := by
          simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, a', b']
          group
        have hinit_p : (init ++ [a']).prod p₀ = p₀ := by
          have h1 : ((init ++ [a']).prod * b') p₀ = p₀ := by rwa [← hprod_eq]
          change (init ++ [a']).prod (b' p₀) = p₀ at h1
          rwa [hb'_p] at h1
        have ha'_homeo : IsHomeo a' := isHomeo_mul ha.1 (isHomeo_inv hr_homeo)
        have ha'_fix : FixesOpen a' := by
          refine ⟨Wa, hWa, hneWa, fun x hx => ?_⟩
          change a (r.symm x) = x
          have hrx : r.symm x = x := by rw [Equiv.symm_apply_eq]; exact (hfixWa x hx).symm
          rw [hrx]
          exact hfixa x (hWaSub hx)
        have hb'_homeo : IsHomeo b' := isHomeo_mul hr_homeo hb.1
        have hb'_fix : FixesOpen b' := by
          refine ⟨Wb, hWb, hneWb, fun x hx => ?_⟩
          change r (b x) = x
          rw [hfixb x (hWbSub hx), hfixWb x hx]
        have hinit_len : (init ++ [a']).length = k' + 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
          omega
        have hinit_all : ∀ g ∈ init ++ [a'], IsHomeo g ∧ FixesOpen g := by
          intro g hg
          rcases List.mem_append.mp hg with h | h
          · exact hl g (by simp [h])
          · simp only [List.mem_singleton] at h; subst h; exact ⟨ha'_homeo, ha'_fix⟩
        have hih := ih (init ++ [a']) hinit_len hinit_all hinit_p
        have hb'_top : TopStable (sphToEuc p₀ b' hb'_p) :=
          topStable_sphToEuc_single (by omega) p₀ b' hb'_p hb'_homeo hb'_fix
        have hcomp : sphToEuc p₀ (init ++ [a, b]).prod hfix =
            sphToEuc p₀ (init ++ [a']).prod hinit_p * sphToEuc p₀ b' hb'_p := by
          rw [← sphToEuc_mul p₀ (init ++ [a']).prod b' hinit_p hb'_p]
          ext1 u
          simp [sphToEuc, hprod_eq]
        rw [hcomp]
        exact topStable_mul hih hb'_top
  exact hmain l.length l rfl hl hfv

/-! Section 5: Orientation-preserving affine maps on Euc n are LipStable -/

private lemma lipStable_translation {n : ℕ} (v : Euc n) :
    LipStable (Equiv.addRight v) := by
  by_cases hv : v = 0
  · subst hv
    have : Equiv.addRight (0 : Euc n) = 1 := by ext1 x; simp
    rw [this]; exact lipStable_one
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : Euc n := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    simp [e, norm_smul, hv_pos.ne']
  let h : ℝ → ℝ := fun t => t + min ‖v‖ (max 0 t)
  let hinv : ℝ → ℝ := fun s => s - min ‖v‖ (max 0 (s / 2))
  have hh_left : ∀ t : ℝ, hinv (h t) = t := by
    intro t
    simp only [h, hinv]
    by_cases h1 : t ≤ 0
    · have h2 : max (0 : ℝ) t = 0 := max_eq_left h1
      have h3 : min ‖v‖ (0 : ℝ) = 0 := min_eq_right hv_pos.le
      have h4 : max (0 : ℝ) (t / 2) = 0 := max_eq_left (by linarith)
      rw [h2, h3, add_zero, h4, h3, sub_zero]
    · push Not at h1
      by_cases h2 : t ≤ ‖v‖
      · have h3 : max (0 : ℝ) t = t := max_eq_right h1.le
        have h4 : min ‖v‖ t = t := min_eq_right h2
        have h5 : (t + t) / 2 = t := by ring
        rw [h3, h4, h5, h3, h4]; ring
      · push Not at h2
        have h3 : max (0 : ℝ) t = t := max_eq_right (by linarith)
        have h4 : min ‖v‖ t = ‖v‖ := min_eq_left h2.le
        have h5 : max (0 : ℝ) ((t + ‖v‖) / 2) = (t + ‖v‖) / 2 := max_eq_right (by linarith)
        have h6 : min ‖v‖ ((t + ‖v‖) / 2) = ‖v‖ := min_eq_left (by linarith)
        rw [h3, h4, h5, h6]; ring
  have hh_right : ∀ s : ℝ, h (hinv s) = s := by
    intro s
    simp only [h, hinv]
    by_cases h1 : s ≤ 0
    · have h2 : max (0 : ℝ) (s / 2) = 0 := max_eq_left (by linarith)
      have h3 : min ‖v‖ (0 : ℝ) = 0 := min_eq_right hv_pos.le
      have h4 : max (0 : ℝ) s = 0 := max_eq_left h1
      rw [h2, h3, sub_zero, h4, h3, add_zero]
    · push Not at h1
      by_cases h2 : s ≤ 2 * ‖v‖
      · have h3 : max (0 : ℝ) (s / 2) = s / 2 := max_eq_right (by linarith)
        have h4 : min ‖v‖ (s / 2) = s / 2 := min_eq_right (by linarith)
        have h5 : s - s / 2 = s / 2 := by ring
        rw [h3, h4, h5, h3, h4]; ring
      · push Not at h2
        have h3 : max (0 : ℝ) (s / 2) = s / 2 := max_eq_right (by linarith)
        have h4 : min ‖v‖ (s / 2) = ‖v‖ := min_eq_left (by linarith)
        have h5 : max (0 : ℝ) (s - ‖v‖) = s - ‖v‖ := max_eq_right (by linarith)
        have h6 : min ‖v‖ (s - ‖v‖) = ‖v‖ := min_eq_left (by linarith)
        rw [h3, h4, h5, h6]; ring
  let g : Equiv.Perm (Euc n) :=
    { toFun := fun x => x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e
      invFun := fun y => y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e
      left_inv := fun x => by
        dsimp only
        have hin : ⟪x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e, e⟫_ℝ = h ⟪x, e⟫_ℝ := by
          rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
          simp [h]
        rw [hin]
        have hsub : min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 (h ⟪x, e⟫_ℝ / 2)) = 0 := by
          have := hh_left ⟪x, e⟫_ℝ
          simp only [h, hinv] at this
          linarith
        calc x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e - min ‖v‖ (max 0 (h ⟪x, e⟫_ℝ / 2)) • e
            = x + (min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 (h ⟪x, e⟫_ℝ / 2))) • e := by module
          _ = x := by rw [hsub, zero_smul, add_zero]
      right_inv := fun y => by
        dsimp only
        have hin : ⟪y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e, e⟫_ℝ = hinv ⟪y, e⟫_ℝ := by
          rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he_norm]
          simp [hinv]
        rw [hin]
        have hsub : -min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) + min ‖v‖ (max 0 (hinv ⟪y, e⟫_ℝ)) = 0 := by
          have := hh_right ⟪y, e⟫_ℝ
          simp only [h, hinv] at this
          linarith
        calc y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e + min ‖v‖ (max 0 (hinv ⟪y, e⟫_ℝ)) • e
            = y + (-min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) + min ‖v‖ (max 0 (hinv ⟪y, e⟫_ℝ))) • e := by module
          _ = y := by rw [hsub, zero_smul, add_zero] }
  have hg_lip : IsBiLipschitz g := by
    refine ⟨2, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [g, Equiv.coe_fn_mk, dist_eq_norm, NNReal.coe_ofNat]
      have hsub : (x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e) - (y + min ‖v‖ (max 0 ⟪y, e⟫_ℝ) • e) =
          (x - y) + (min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 ⟪y, e⟫_ℝ)) • e := by module
      rw [hsub]
      have htr := norm_add_le (x - y) ((min ‖v‖ (max 0 ⟪x, e⟫_ℝ) - min ‖v‖ (max 0 ⟪y, e⟫_ℝ)) • e)
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at htr
      have h1 := abs_min_const_sub_le ‖v‖ (max 0 ⟪x, e⟫_ℝ) (max 0 ⟪y, e⟫_ℝ)
      have h2 := abs_max_zero_sub_le ⟪x, e⟫_ℝ ⟪y, e⟫_ℝ
      have h3 : |⟪x, e⟫_ℝ - ⟪y, e⟫_ℝ| ≤ ‖x - y‖ := by
        rw [← inner_sub_left]
        simpa [he_norm] using abs_real_inner_le_norm (x - y) e
      linarith
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [g, Equiv.coe_fn_symm_mk, dist_eq_norm, NNReal.coe_ofNat]
      have hsub : (x - min ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) • e) -
          (y - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2)) • e) =
          (x - y) - (min ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2))) • e := by
        module
      rw [hsub]
      have htr := norm_sub_le (x - y)
        ((min ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) - min ‖v‖ (max 0 (⟪y, e⟫_ℝ / 2))) • e)
      rw [norm_smul, he_norm, mul_one, Real.norm_eq_abs] at htr
      have h1 := abs_min_const_sub_le ‖v‖ (max 0 (⟪x, e⟫_ℝ / 2)) (max 0 (⟪y, e⟫_ℝ / 2))
      have h2 := abs_max_zero_sub_le (⟪x, e⟫_ℝ / 2) (⟪y, e⟫_ℝ / 2)
      have h3 : |⟪x, e⟫_ℝ / 2 - ⟪y, e⟫_ℝ / 2| ≤ ‖x - y‖ := by
        have heq : ⟪x, e⟫_ℝ / 2 - ⟪y, e⟫_ℝ / 2 = ⟪x - y, e⟫_ℝ / 2 := by rw [inner_sub_left]; ring
        rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := abs_real_inner_le_norm (x - y) e
        rw [he_norm, mul_one] at this
        linarith [norm_nonneg (x - y)]
      linarith
  have htr_lip : IsBiLipschitz (Equiv.addRight v) := by
    refine ⟨1, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [dist_eq_norm]
    · rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [dist_eq_norm]
  refine lipStable_of_agree_and_fix htr_lip hg_lip ?_ ?_
  · refine ⟨{x : Euc n | ⟪x, e⟫_ℝ < 0},
      isOpen_lt (continuous_id.inner continuous_const) continuous_const,
      ⟨-e, by simp [he_norm]⟩, fun x hx => ?_⟩
    change ⟪x, e⟫_ℝ < 0 at hx
    change x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e = x
    have h1 : max (0 : ℝ) ⟪x, e⟫_ℝ = 0 := max_eq_left hx.le
    have h2 : min ‖v‖ (0 : ℝ) = 0 := min_eq_right hv_pos.le
    rw [h1, h2, zero_smul, add_zero]
  · refine ⟨{x : Euc n | ‖v‖ < ⟪x, e⟫_ℝ},
      isOpen_lt continuous_const (continuous_id.inner continuous_const),
      ⟨(‖v‖ + 1) • e, by simp [inner_smul_left, he_norm]⟩, fun x hx => ?_⟩
    change ‖v‖ < ⟪x, e⟫_ℝ at hx
    change x + min ‖v‖ (max 0 ⟪x, e⟫_ℝ) • e = x + v
    have h1 : max (0 : ℝ) ⟪x, e⟫_ℝ = ⟪x, e⟫_ℝ := max_eq_right (by linarith)
    have h2 : min ‖v‖ ⟪x, e⟫_ℝ = ‖v‖ := min_eq_left hx.le
    rw [h1, h2]
    simp [e, smul_smul, mul_inv_cancel₀ hv_pos.ne']

private noncomputable def matToCLE {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Euc n ≃L[ℝ] Euc n :=
  ((EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv.trans
    (((Matrix.toLin' M).equivOfDetNeZero (by simpa using hM)).trans
      (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv

private noncomputable def matToPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    Equiv.Perm (Euc n) :=
  (matToCLE M hM).toEquiv

private lemma matToPerm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (x : Euc n) (i : Fin n) :
    matToPerm M hM x i = ∑ j : Fin n, M i j * x j := by
  simp [matToPerm, matToCLE, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma matToPerm_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    matToPerm (A * B) (by simp [hA, hB]) = matToPerm A hA * matToPerm B hB := by
  ext x i
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, matToPerm_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

private lemma isBiLipschitz_cle {n : ℕ} (e : Euc n ≃L[ℝ] Euc n) :
    IsBiLipschitz e.toEquiv := by
  refine ⟨max ‖e.toContinuousLinearMap‖₊ ‖e.symm.toContinuousLinearMap‖₊, ?_, ?_⟩
  · exact e.toContinuousLinearMap.lipschitz.weaken (le_max_left _ _)
  · exact e.symm.toContinuousLinearMap.lipschitz.weaken (le_max_right _ _)

private lemma isBiLipschitz_matToPerm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0) :
    IsBiLipschitz (matToPerm M hM) :=
  isBiLipschitz_cle (matToCLE M hM)

private lemma lipStable_transvection {n : ℕ} (t : Matrix.TransvectionStruct (Fin n) ℝ) :
    LipStable (matToPerm t.toMatrix (by simp)) := by
  let g : Equiv.Perm (Euc n) :=
    { toFun := fun x => x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)
      invFun := fun y => y - (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)
      left_inv := fun x => by
        ext k
        have hxj : (x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)) t.j = x t.j := by
          simp [t.hij.symm]
        simp [hxj]
      right_inv := fun y => by
        ext k
        have hyj : (y - (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)) t.j = y t.j := by
          simp [t.hij.symm]
        simp [hyj] }
  have hg_lip : IsBiLipschitz g := by
    set K : NNReal := Real.toNNReal (1 + |t.c|)
    have hK_coe : (K : ℝ) = 1 + |t.c| := Real.coe_toNNReal _ (by positivity)
    refine ⟨K, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe]
      simp only [g, Equiv.coe_fn_mk, dist_eq_norm]
      have hsub : (x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)) -
          (y + (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)) =
          (x - y) + (t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ) := by
        module
      rw [hsub]
      have htr := norm_add_le (x - y)
        ((t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ))
      have he : ‖(EuclideanSpace.single t.i (1 : ℝ) : Euc n)‖ = 1 := by simp
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul] at htr
      have h1 := abs_max_zero_sub_le (x t.j) (y t.j)
      have h2 : |x t.j - y t.j| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) t.j
      nlinarith [abs_nonneg t.c]
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe]
      simp only [g, Equiv.coe_fn_symm_mk, dist_eq_norm]
      have hsub : (x - (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ)) -
          (y - (t.c * max 0 (y t.j)) • EuclideanSpace.single t.i (1 : ℝ)) =
          (x - y) - (t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ) := by
        module
      rw [hsub]
      have htr := norm_sub_le (x - y)
        ((t.c * (max 0 (x t.j) - max 0 (y t.j))) • EuclideanSpace.single t.i (1 : ℝ))
      have he : ‖(EuclideanSpace.single t.i (1 : ℝ) : Euc n)‖ = 1 := by simp
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_mul] at htr
      have h1 := abs_max_zero_sub_le (x t.j) (y t.j)
      have h2 : |x t.j - y t.j| ≤ ‖x - y‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) t.j
      nlinarith [abs_nonneg t.c]
  refine lipStable_of_agree_and_fix (isBiLipschitz_matToPerm t.toMatrix (by simp)) hg_lip ?_ ?_
  · refine ⟨{x : Euc n | x t.j < 0},
      isOpen_lt (PiLp.continuous_apply 2 _ t.j) continuous_const,
      ⟨-EuclideanSpace.single t.j (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change x t.j < 0 at hx
    change x + (t.c * max 0 (x t.j)) • EuclideanSpace.single t.i (1 : ℝ) = x
    rw [max_eq_left hx.le, mul_zero, zero_smul, add_zero]
  · refine ⟨{x : Euc n | 0 < x t.j},
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ t.j),
      ⟨EuclideanSpace.single t.j (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change 0 < x t.j at hx
    ext k
    simp only [g, Equiv.coe_fn_mk, matToPerm_apply, Matrix.TransvectionStruct.toMatrix,
      Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, max_eq_right hx.le]
    by_cases hki : k = t.i
    · rw [hki]
      have hsum : ∑ l : Fin n, ((if t.i = l then (1 : ℝ) else 0) +
          (if t.i = t.i ∧ t.j = l then t.c else 0)) * x l = x t.i + t.c * x t.j := by
        simp [add_mul, Finset.sum_add_distrib]
      simpa [PiLp.single_apply] using hsum.symm
    · have hsum : ∑ l : Fin n, ((if k = l then (1 : ℝ) else 0) +
          (if t.i = k ∧ t.j = l then t.c else 0)) * x l = x k := by
        have hne : ¬(t.i = k) := fun h => hki h.symm
        simp [hne]
      simpa [PiLp.single_apply, hki] using hsum.symm

private lemma lipStable_pos_single_diag {n : ℕ} (i₀ : Fin n) (a : ℝ) (ha : 0 < a) :
    let D : Fin n → ℝ := Function.update (fun _ => (1 : ℝ)) i₀ a
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
      by_cases hj : j = i₀
      · subst hj; simp [D, ha.ne']
      · simp [D, hj])) := by
  intro D
  let h : ℝ → ℝ := fun t => if 0 ≤ t then a * t else t
  let hinv : ℝ → ℝ := fun s => if 0 ≤ s then a⁻¹ * s else s
  have h1 : ∀ t, hinv (h t) = t := by
    intro t; simp only [h, hinv]
    by_cases ht : 0 ≤ t
    · have : 0 ≤ a * t := mul_nonneg ha.le ht
      simp [ht, this, ← mul_assoc, inv_mul_cancel₀ ha.ne']
    · simp [ht]
  have h2 : ∀ s, h (hinv s) = s := by
    intro s; simp only [h, hinv]
    by_cases hs : 0 ≤ s
    · have : 0 ≤ a⁻¹ * s := mul_nonneg (inv_nonneg.mpr ha.le) hs
      simp [hs, this, ← mul_assoc, mul_inv_cancel₀ ha.ne']
    · simp [hs]
  have hlip_piece : ∀ c : ℝ, 0 < c → ∀ s t : ℝ,
      |(if 0 ≤ s then c * s else s) - (if 0 ≤ t then c * t else t)| ≤ max c 1 * |s - t| := by
    intro c hc s t
    by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t
    · simp only [hs, ht, ↓reduceIte, ← mul_sub, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_right (le_max_left c 1) (abs_nonneg _)
    · push Not at ht
      simp only [hs, ht.not_ge, ↓reduceIte]
      rw [abs_of_nonneg (by nlinarith), abs_of_nonneg (by linarith)]
      nlinarith [le_max_left c 1, le_max_right c 1]
    · push Not at hs
      simp only [hs.not_ge, ht, ↓reduceIte]
      rw [abs_of_nonpos (by nlinarith), abs_of_nonpos (by linarith)]
      nlinarith [le_max_left c 1, le_max_right c 1]
    · simp only [hs, ht, ↓reduceIte]
      nlinarith [le_max_right c 1, abs_nonneg (s - t)]
  let g : Equiv.Perm (Euc n) :=
    { toFun := fun x => WithLp.toLp 2 (Function.update (fun j => x j) i₀ (h (x i₀)))
      invFun := fun y => WithLp.toLp 2 (Function.update (fun j => y j) i₀ (hinv (y i₀)))
      left_inv := fun x => by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [h1]
        · simp [hj]
      right_inv := fun y => by
        ext j; by_cases hj : j = i₀
        · subst hj; simp [h2]
        · simp [hj] }
  have hg_lip : IsBiLipschitz g := by
    set K_r : ℝ := max (max a 1) (max a⁻¹ 1)
    have hKr : 0 ≤ K_r := le_trans (by norm_num) (le_trans (le_max_right a 1) (le_max_left _ _))
    set K : NNReal := Real.toNNReal K_r
    have hK_coe : (K : ℝ) = K_r := Real.coe_toNNReal K_r hKr
    refine ⟨K, ?_, ?_⟩
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe, dist_eq_norm, dist_eq_norm]
      have hsq : ‖g x - g y‖ ^ 2 ≤ (K_r * ‖x - y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i₀
        · subst hj
          simp only [g, Equiv.coe_fn_mk, PiLp.sub_apply, Function.update_self, Real.norm_eq_abs]
          have := hlip_piece a ha (x j) (y j)
          have hKa : max a 1 ≤ K_r := le_max_left _ _
          have hle : |h (x j) - h (y j)| ≤ K_r * |x j - y j| :=
            le_trans this (mul_le_mul_of_nonneg_right hKa (abs_nonneg _))
          nlinarith [abs_nonneg (h (x j) - h (y j)), abs_nonneg (x j - y j)]
        · simp only [g, Equiv.coe_fn_mk, PiLp.sub_apply, Function.update_of_ne hj, Real.norm_eq_abs]
          have hK1 : 1 ≤ K_r := le_trans (le_max_right a 1) (le_max_left _ _)
          have hK1sq : 1 ≤ K_r ^ 2 := by nlinarith
          nlinarith [sq_nonneg |x j - y j|]
      have hKr_nn : 0 ≤ K_r * ‖x - y‖ := mul_nonneg hKr (norm_nonneg _)
      nlinarith [norm_nonneg (g x - g y)]
    · rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      rw [hK_coe, dist_eq_norm, dist_eq_norm]
      have hsq : ‖g.symm x - g.symm y‖ ^ 2 ≤ (K_r * ‖x - y‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hj : j = i₀
        · subst hj
          simp only [g, Equiv.coe_fn_symm_mk, PiLp.sub_apply, Function.update_self, Real.norm_eq_abs]
          have := hlip_piece a⁻¹ (inv_pos.mpr ha) (x j) (y j)
          have hKa : max a⁻¹ 1 ≤ K_r := le_max_right _ _
          have hle : |hinv (x j) - hinv (y j)| ≤ K_r * |x j - y j| :=
            le_trans this (mul_le_mul_of_nonneg_right hKa (abs_nonneg _))
          nlinarith [abs_nonneg (hinv (x j) - hinv (y j)), abs_nonneg (x j - y j)]
        · simp only [g, Equiv.coe_fn_symm_mk, PiLp.sub_apply, Function.update_of_ne hj,
            Real.norm_eq_abs]
          have hK1 : 1 ≤ K_r := le_trans (le_max_right a 1) (le_max_left _ _)
          have hK1sq : 1 ≤ K_r ^ 2 := by nlinarith
          nlinarith [sq_nonneg |x j - y j|]
      have hKr_nn : 0 ≤ K_r * ‖x - y‖ := mul_nonneg hKr (norm_nonneg _)
      nlinarith [norm_nonneg (g.symm x - g.symm y)]
  refine lipStable_of_agree_and_fix (isBiLipschitz_matToPerm _ _) hg_lip ?_ ?_
  · refine ⟨{x : Euc n | x i₀ < 0},
      isOpen_lt (PiLp.continuous_apply 2 _ i₀) continuous_const,
      ⟨-EuclideanSpace.single i₀ (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change x i₀ < 0 at hx
    ext j; by_cases hj : j = i₀
    · rw [hj]; simp [g, h, hx.not_ge]
    · simp [g, hj]
  · refine ⟨{x : Euc n | 0 < x i₀},
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i₀),
      ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp⟩, fun x hx => ?_⟩
    change 0 < x i₀ at hx
    ext j
    simp only [g, Equiv.coe_fn_mk, matToPerm_apply, Matrix.diagonal_apply, WithLp.ofLp_toLp]
    by_cases hj : j = i₀
    · rw [hj]; simp [D, h, hx.le]
    · simp [D, hj]

private lemma lipStable_neg_pair_diag {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    let D : Fin n → ℝ := fun k => if k = i ∨ k = j then -1 else 1
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => by by_cases h : k = i ∨ k = j <;> simp [D, h])) := by
  intro D
  let t1 : Matrix.TransvectionStruct (Fin n) ℝ := ⟨i, j, hij, 1⟩
  let t2 : Matrix.TransvectionStruct (Fin n) ℝ := ⟨j, i, hij.symm, -1⟩
  let R : Matrix (Fin n) (Fin n) ℝ := t1.toMatrix * t2.toMatrix * t1.toMatrix
  have hR_det : R.det ≠ 0 := by simp [R]
  have hR_perm : ∀ (x : Euc n) (k : Fin n),
      matToPerm R hR_det x k =
        if k = i then x j else if k = j then -(x i) else x k := by
    have ht1_app : ∀ (x : Euc n) (k : Fin n),
        matToPerm t1.toMatrix (by simp) x k = if k = i then x i + x j else x k := by
      intro x k
      rw [matToPerm_apply]
      simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, t1,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
      by_cases hki : k = i
      · rw [hki]; simp
      · have : ¬(i = k) := fun h => hki h.symm
        simp [this, hki]
    have ht2_app : ∀ (x : Euc n) (k : Fin n),
        matToPerm t2.toMatrix (by simp) x k = if k = j then x j - x i else x k := by
      intro x k
      rw [matToPerm_apply]
      simp only [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, t2,
        Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
      by_cases hkj : k = j
      · rw [hkj]; simp [sub_eq_add_neg]
      · have : ¬(j = k) := fun h => hkj h.symm
        simp [this, hkj]
    have hmul : matToPerm R hR_det =
        matToPerm t1.toMatrix (by simp) * matToPerm t2.toMatrix (by simp) *
        matToPerm t1.toMatrix (by simp) := by
      rw [← matToPerm_mul, ← matToPerm_mul]
    intro x k
    rw [hmul]
    change matToPerm t1.toMatrix (by simp)
      (matToPerm t2.toMatrix (by simp) (matToPerm t1.toMatrix (by simp) x)) k = _
    simp only [ht1_app, ht2_app]
    by_cases hki : k = i
    · rw [hki]; simp [hij, hij.symm]
    · by_cases hkj : k = j
      · rw [hkj]; simp [hij.symm]
      · simp [hki, hkj]
  have hsq : matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      refine Finset.prod_ne_zero_iff.mpr fun k _ => by by_cases h : k = i ∨ k = j <;> simp [D, h]) =
      matToPerm R hR_det * matToPerm R hR_det := by
    ext x k
    change matToPerm (Matrix.diagonal D) _ x k = matToPerm R hR_det (matToPerm R hR_det x) k
    rw [matToPerm_apply]
    simp only [Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, hR_perm]
    by_cases hki : k = i
    · rw [hki]; simp [D, hij.symm]
    · by_cases hkj : k = j
      · rw [hkj]; simp [D, hij.symm]
      · simp [D, hki, hkj]
  have hR_lip : LipStable (matToPerm R hR_det) := by
    have h1 : LipStable (matToPerm t1.toMatrix (by simp)) := lipStable_transvection t1
    have h2 : LipStable (matToPerm t2.toMatrix (by simp)) := lipStable_transvection t2
    have hmul : matToPerm R hR_det =
        matToPerm t1.toMatrix (by simp) * matToPerm t2.toMatrix (by simp) *
        matToPerm t1.toMatrix (by simp) := by
      rw [← matToPerm_mul, ← matToPerm_mul]
    rw [hmul]
    exact lipStable_mul (lipStable_mul h1 h2) h1
  rw [hsq]
  exact lipStable_mul hR_lip hR_lip

private lemma lipStable_pos_diag {n : ℕ} (D : Fin n → ℝ) (hD : ∀ i, 0 < D i) :
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hD i).ne')) := by
  have hgen : ∀ S : Finset (Fin n),
      let Ds : Fin n → ℝ := fun i => if i ∈ S then D i else 1
      LipStable (matToPerm (Matrix.diagonal Ds) (by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [Ds, h, (hD i).ne'])) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro Ds
      have h2 : matToPerm (Matrix.diagonal Ds) (by
          rw [Matrix.det_diagonal]
          exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [Ds]) = 1 := by
        ext x i; simp [matToPerm_apply, Matrix.one_apply, Ds]
      rw [h2]; exact lipStable_one
    | @insert a S haS ih =>
      intro Ds
      let D_prev : Fin n → ℝ := fun i => if i ∈ S then D i else 1
      let D_a : Fin n → ℝ := Function.update (fun _ => (1 : ℝ)) a (D a)
      have hmul : Matrix.diagonal Ds = Matrix.diagonal D_a * Matrix.diagonal D_prev := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        by_cases hi : i = a
        · subst hi; simp [Ds, D_a, D_prev, haS]
        · simp [Ds, D_a, D_prev, hi]
      have hDs_det : (Matrix.diagonal Ds).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
        by_cases h : i ∈ insert a S
        · rw [show Ds i = D i from if_pos h]; exact (hD i).ne'
        · rw [show Ds i = 1 from if_neg h]; exact one_ne_zero
      have hDa_det : (Matrix.diagonal D_a).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
        by_cases hj : j = a
        · subst hj; simp [D_a, (hD j).ne']
        · simp [D_a, hj]
      have hDp_det : (Matrix.diagonal D_prev).det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D_prev, h, (hD i).ne']
      have hpa : LipStable (matToPerm (Matrix.diagonal D_a) hDa_det) :=
        lipStable_pos_single_diag a (D a) (hD a)
      have hperm : matToPerm (Matrix.diagonal Ds) hDs_det =
          matToPerm (Matrix.diagonal D_a) hDa_det * matToPerm (Matrix.diagonal D_prev) hDp_det := by
        rw [← matToPerm_mul]; congr 1
      rw [hperm]
      exact lipStable_mul hpa ih
  have hfinal := hgen Finset.univ
  convert hfinal using 2
  ext i j; simp

private lemma lipStable_sign_diag_even {n : ℕ} (S : Finset (Fin n)) (heven : Even S.card) :
    let D : Fin n → ℝ := fun i => if i ∈ S then -1 else 1
    LipStable (matToPerm (Matrix.diagonal D) (by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D, h])) := by
  rcases heven with ⟨k, hk⟩
  induction k generalizing S with
  | zero =>
    intro D
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have h1 : matToPerm (Matrix.diagonal D) (by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D, h]) = 1 := by
      ext x i; simp [matToPerm_apply, Matrix.one_apply, D, hS]
    rw [h1]; exact lipStable_one
  | succ k ih =>
    intro D
    rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨a, ha, b, hb, hab⟩
    set S' := (S.erase a).erase b
    have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have hcard' : S'.card = k + k := by
      have h1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem ha
      have h2 : S'.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb_in
      omega
    let D_ab : Fin n → ℝ := fun i => if i = a ∨ i = b then -1 else 1
    let D' : Fin n → ℝ := fun i => if i ∈ S' then -1 else 1
    have hmul : Matrix.diagonal D = Matrix.diagonal D_ab * Matrix.diagonal D' := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hia : i = a
      · subst hia; simp [D, D_ab, D', S', ha]
      · by_cases hib : i = b
        · subst hib; simp [D, D_ab, D', S', hb]
        · simp [D, D_ab, D', S', hia, hib]
    have hD_det : (Matrix.diagonal D).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D, h]
    have hDab_det : (Matrix.diagonal D_ab).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i = a ∨ i = b <;> simp [D_ab, h]
    have hD'_det : (Matrix.diagonal D').det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S' <;> simp [D', h]
    have hp1 := lipStable_neg_pair_diag a b hab
    have hp2 := ih S' hcard'
    have hperm : matToPerm (Matrix.diagonal D) hD_det =
        matToPerm (Matrix.diagonal D_ab) hDab_det * matToPerm (Matrix.diagonal D') hD'_det := by
      rw [← matToPerm_mul]; congr 1
    rw [hperm]
    exact lipStable_mul hp1 hp2

private lemma lipStable_matrix_pos_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : 0 < M.det) :
    LipStable (matToPerm M hM.ne') := by
  let P : Matrix (Fin n) (Fin n) ℝ → Prop := fun A =>
    ∃ hA : 0 < A.det, LipStable (matToPerm A hA.ne')
  suffices h : P M from h.2
  apply Matrix.diagonal_transvection_induction P M
  · intro D hD
    have hDpos : 0 < (Matrix.diagonal D).det := by rw [hD]; exact hM
    refine ⟨hDpos, ?_⟩
    rw [Matrix.det_diagonal] at hDpos
    have hDne : ∀ i, D i ≠ 0 := fun i =>
      (Finset.prod_ne_zero_iff.mp hDpos.ne') i (Finset.mem_univ i)
    set S : Finset (Fin n) := Finset.univ.filter (fun i => D i < 0)
    have hDabs : ∀ i, 0 < |D i| := fun i => abs_pos.mpr (hDne i)
    let D_sign : Fin n → ℝ := fun i => if i ∈ S then -1 else 1
    let D_abs : Fin n → ℝ := fun i => |D i|
    have hfactor : Matrix.diagonal D = Matrix.diagonal D_sign * Matrix.diagonal D_abs := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      by_cases hi : D i < 0
      · simp [D_sign, D_abs, S, hi, abs_of_neg hi]
      · have hge : 0 ≤ D i := not_lt.mp hi
        simp [D_sign, D_abs, S, hi, abs_of_nonneg hge]
    have heven : Even S.card := by
      have hprod_eq : ∏ i : Fin n, D i = (-1 : ℝ) ^ S.card * ∏ i : Fin n, |D i| := by
        have h1 : ∏ i : Fin n, D i = ∏ i : Fin n, (D_sign i * D_abs i) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          by_cases hi : D i < 0
          · simp [D_sign, D_abs, S, hi, abs_of_neg hi]
          · have hge : 0 ≤ D i := not_lt.mp hi
            simp [D_sign, D_abs, S, hi, abs_of_nonneg hge]
        rw [h1, Finset.prod_mul_distrib]
        congr 1
        simp only [D_sign]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
        congr 1
        simp
      have hpos_abs : 0 < ∏ i : Fin n, |D i| := Finset.prod_pos fun i _ => hDabs i
      have hneg1_pos : 0 < (-1 : ℝ) ^ S.card := by nlinarith
      rcases Nat.even_or_odd S.card with he | ho
      · exact he
      · exfalso
        rw [ho.neg_one_pow] at hneg1_pos
        linarith
    have hs := lipStable_sign_diag_even S heven
    have ha := lipStable_pos_diag D_abs hDabs
    have hD_det : (Matrix.diagonal D).det ≠ 0 := by rw [hD]; exact hM.ne'
    have hDs_det : (Matrix.diagonal D_sign).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => by by_cases h : i ∈ S <;> simp [D_sign, h]
    have hDa_det : (Matrix.diagonal D_abs).det ≠ 0 := by
      rw [Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (hDabs i).ne'
    have hperm : matToPerm (Matrix.diagonal D) hD_det =
        matToPerm (Matrix.diagonal D_sign) hDs_det * matToPerm (Matrix.diagonal D_abs) hDa_det := by
      rw [← matToPerm_mul]; congr 1
    rw [hperm]
    exact lipStable_mul hs ha
  · intro t
    exact ⟨by simp, lipStable_transvection t⟩
  · rintro A B ⟨hA, hPA⟩ ⟨hB, hPB⟩
    refine ⟨by rw [Matrix.det_mul]; exact mul_pos hA hB, ?_⟩
    have hm : matToPerm (A * B) _ = matToPerm A hA.ne' * matToPerm B hB.ne' :=
      matToPerm_mul A B hA.ne' hB.ne'
    rw [hm]
    exact lipStable_mul hPA hPB

private lemma lipStable_cle_pos_det {n : ℕ} (L : Euc n ≃L[ℝ] Euc n)
    (hdet : 0 < LinearMap.det L.toLinearMap) : LipStable L.toEquiv := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b b L.toLinearMap
  have hMdet : M.det = LinearMap.det L.toLinearMap := LinearMap.det_toMatrix b L.toLinearMap
  have hMpos : 0 < M.det := by rw [hMdet]; exact hdet
  have hperm : L.toEquiv = matToPerm M hMpos.ne' := by
    ext x i
    rw [matToPerm_apply]
    have hx : x = ∑ j : Fin n, b.repr x j • b j := (b.sum_repr x).symm
    have hrepr : ∀ y : Euc n, ∀ j : Fin n, b.repr y j = y j := fun y j => by
      simp [b, EuclideanSpace.basisFun_repr]
    conv_lhs => rw [hx]
    change (L.toLinearMap (∑ j : Fin n, b.repr x j • b j)) i = _
    rw [map_sum]
    have hsum_apply : ∀ (f : Fin n → Euc n), (∑ j : Fin n, f j) i = ∑ j : Fin n, (f j) i := by
      intro f
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, PiLp.smul_apply, smul_eq_mul, hrepr x j]
    have hMij : M i j = (L.toLinearMap (b j)) i := by
      change LinearMap.toMatrix b b L.toLinearMap i j = (L.toLinearMap (b j)) i
      rw [LinearMap.toMatrix_apply, hrepr]
    rw [hMij, mul_comm]
  rw [hperm]
  exact lipStable_matrix_pos_det M hMpos

/-! Section 6: Hypotheses H1, H2, H3 and Main Reduction Theorem -/

/-- Dimension 1: every orientation-preserving bi-Lipschitz homeomorphism of `S^1` is `LipStable`. -/
def H1 : Prop :=
  ∀ f : Equiv.Perm (Sph 1), IsBiLipschitz f → TopStable f → LipStable f

/-- Rademacher + orientation preservation: every globally bi-Lipschitz `TopStable` permutation of
`ℝ^n` (`n >= 2`) has a differentiability point with invertible derivative of positive determinant. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ F : Equiv.Perm (EuclideanSpace ℝ (Fin n)),
    IsBiLipschitz F → TopStable F →
    ∃ (p : EuclideanSpace ℝ (Fin n))
      (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)),
      HasFDerivAt F L.toContinuousLinearMap p ∧ 0 < LinearMap.det L.toLinearMap

/-- Sullivan-Tukia-Vaisala local stabilization: for each `n >= 2` and `K`, every globally
`K`-bi-Lipschitz permutation of `ℝ^n` sufficiently `C^0`-close to the identity on the unit ball
is `LipStable`. -/
def H3 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
  ∀ K : NNReal, ∃ ε : ℝ, 0 < ε ∧
  ∀ F : Equiv.Perm (EuclideanSpace ℝ (Fin n)),
    LipschitzWith K F → LipschitzWith K F.symm →
    (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1, dist (F x) x < ε) →
    LipStable F

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_462318.main := by
  intro h1 h2 h3 n f hlip htop
  match n with
  | 0 => exact case_zero f htop
  | 1 => exact h1 f hlip htop
  | n + 2 =>
    have hn2 : 2 ≤ n + 2 := by omega
    have hn1 : 1 ≤ n + 2 := by omega
    let p₀ : Sph (n + 2) := ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
    rcases sphere_transitivity hn1 (f p₀) p₀ with ⟨r, hr_lip, hr_fix, hr_map⟩
    set f₁ : Equiv.Perm (Sph (n + 2)) := r * f
    have hf1_p : f₁ p₀ = p₀ := hr_map
    have hf1_lip : IsBiLipschitz f₁ := isBiLipschitz_mul hr_lip hlip
    have hr_stab : LipStable r := lipStable_single hr_lip hr_fix
    have hf1_top : TopStable f₁ := topStable_mul (topStable_of_lipStable hr_stab) htop
    set F : Equiv.Perm (Euc (n + 2)) := sphToEuc p₀ f₁ hf1_p
    have hF_lip : IsBiLipschitz F := isBiLipschitz_sphToEuc p₀ f₁ hf1_p hf1_lip
    have hF_top : TopStable F := topStable_sphToEuc hn2 p₀ f₁ hf1_p hf1_top
    rcases h2 (n + 2) hn2 F hF_lip hF_top with ⟨p, L, hFderiv, hLdet⟩
    set Tp : Equiv.Perm (Euc (n + 2)) := Equiv.addRight p
    set TFp : Equiv.Perm (Euc (n + 2)) := Equiv.addRight (-F p)
    set Linv : Equiv.Perm (Euc (n + 2)) := L.symm.toEquiv
    set F₂ : Equiv.Perm (Euc (n + 2)) := Linv * TFp * F * Tp
    have hTp_lip : IsBiLipschitz Tp := ⟨1,
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [Tp, dist_eq_norm],
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [Tp, dist_eq_norm]⟩
    have hTFp_lip : IsBiLipschitz TFp := ⟨1,
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [TFp, dist_eq_norm],
      by rw [lipschitzWith_iff_dist_le_mul]; intro x y; simp [TFp, dist_eq_norm]⟩
    have hLinv_lip : IsBiLipschitz Linv := isBiLipschitz_cle L.symm
    have hF2_lip : IsBiLipschitz F₂ :=
      isBiLipschitz_mul (isBiLipschitz_mul (isBiLipschitz_mul hLinv_lip hTFp_lip) hF_lip) hTp_lip
    have hF2_zero : F₂ 0 = 0 := by
      change L.symm (F (0 + p) + -F p) = 0
      simp
    have hF2_deriv : HasFDerivAt F₂ (ContinuousLinearMap.id ℝ (Euc (n + 2))) 0 := by
      have h1' : HasFDerivAt (fun x : Euc (n + 2) => x + p)
          (ContinuousLinearMap.id ℝ (Euc (n + 2))) 0 :=
        (hasFDerivAt_id 0).add_const p
      have hF0 : HasFDerivAt F L.toContinuousLinearMap (0 + p) := by simpa using hFderiv
      have h2' : HasFDerivAt (fun x : Euc (n + 2) => F (x + p)) L.toContinuousLinearMap 0 := by
        have hc := hF0.comp 0 h1'
        have hid1 : L.toContinuousLinearMap.comp (ContinuousLinearMap.id ℝ (Euc (n + 2))) =
            L.toContinuousLinearMap := by ext x; simp
        rw [hid1] at hc
        exact hc
      have h3' : HasFDerivAt (fun x : Euc (n + 2) => F (x + p) + -F p)
          L.toContinuousLinearMap 0 := h2'.add_const (-F p)
      have h4' : HasFDerivAt (fun x : Euc (n + 2) => L.symm (F (x + p) + -F p))
          (L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap) 0 :=
        L.symm.toContinuousLinearMap.hasFDerivAt.comp 0 h3'
      have hid : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
          ContinuousLinearMap.id ℝ (Euc (n + 2)) := by
        ext x; simp
      rw [hid] at h4'
      have hfun : (F₂ : Euc (n + 2) → Euc (n + 2)) = fun x => L.symm (F (x + p) + -F p) := by
        ext x; rfl
      rw [hfun]
      exact h4'
    rcases hF2_lip with ⟨K, hK1, hK2⟩
    rcases h3 (n + 2) hn2 K with ⟨ε, hε, h3_app⟩
    have hlittleo := hF2_deriv.isLittleO
    rw [Asymptotics.isLittleO_iff] at hlittleo
    have hbound := hlittleo (show 0 < ε / 2 by linarith)
    rw [Metric.eventually_nhds_iff] at hbound
    rcases hbound with ⟨δ, hδ, hδ_bound⟩
    set sc : ℝ := δ / 2
    have hsc_pos : 0 < sc := half_pos hδ
    let S : Equiv.Perm (Euc (n + 2)) :=
      { toFun := fun x => sc • x
        invFun := fun x => sc⁻¹ • x
        left_inv := fun x => by simp [smul_smul, inv_mul_cancel₀ hsc_pos.ne']
        right_inv := fun x => by simp [smul_smul, mul_inv_cancel₀ hsc_pos.ne'] }
    have hS_lip : IsBiLipschitz S := by
      set Ks : NNReal := Real.toNNReal (max sc sc⁻¹)
      have hKs_coe : (Ks : ℝ) = max sc sc⁻¹ :=
        Real.coe_toNNReal _ (le_trans hsc_pos.le (le_max_left _ _))
      refine ⟨Ks, ?_, ?_⟩
      · rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [hKs_coe]
        simp only [S, Equiv.coe_fn_mk, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos hsc_pos]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · rw [lipschitzWith_iff_dist_le_mul]
        intro x y
        rw [hKs_coe]
        simp only [S, Equiv.coe_fn_symm_mk, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hsc_pos)]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
    set Fr : Equiv.Perm (Euc (n + 2)) := S⁻¹ * F₂ * S
    have hFr_lip1 : LipschitzWith K Fr := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      change dist (sc⁻¹ • F₂ (sc • x)) (sc⁻¹ • F₂ (sc • y)) ≤ K * dist x y
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsc_pos)]
      have h := hK1.dist_le_mul (sc • x) (sc • y)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hsc_pos] at h
      calc sc⁻¹ * ‖F₂ (sc • x) - F₂ (sc • y)‖
          ≤ sc⁻¹ * ((K : ℝ) * (sc * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hsc_pos).le
        _ = (K : ℝ) * dist x y := by rw [dist_eq_norm]; field_simp
    have hFr_lip2 : LipschitzWith K Fr.symm := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      change dist (sc⁻¹ • F₂.symm (sc • x)) (sc⁻¹ • F₂.symm (sc • y)) ≤ K * dist x y
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsc_pos)]
      have h := hK2.dist_le_mul (sc • x) (sc • y)
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hsc_pos] at h
      calc sc⁻¹ * ‖F₂.symm (sc • x) - F₂.symm (sc • y)‖
          ≤ sc⁻¹ * ((K : ℝ) * (sc * ‖x - y‖)) := mul_le_mul_of_nonneg_left h (inv_pos.mpr hsc_pos).le
        _ = (K : ℝ) * dist x y := by rw [dist_eq_norm]; field_simp
    have hFr_close : ∀ x ∈ Metric.ball (0 : Euc (n + 2)) 1, dist (Fr x) x < ε := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hscx : dist (sc • x) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos]
        have hsc_lt : sc < δ := by dsimp only [sc]; linarith
        nlinarith [norm_nonneg x]
      have hb := hδ_bound hscx
      simp only [hF2_zero, sub_zero, ContinuousLinearMap.id_apply] at hb
      change dist (sc⁻¹ • F₂ (sc • x)) x < ε
      rw [dist_eq_norm]
      have heq : sc⁻¹ • F₂ (sc • x) - x = sc⁻¹ • (F₂ (sc • x) - sc • x) := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hsc_pos.ne', one_smul]
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsc_pos)]
      have hbn : ‖F₂ (sc • x) - sc • x‖ ≤ ε / 2 * (sc * ‖x‖) := by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hsc_pos] using hb
      calc sc⁻¹ * ‖F₂ (sc • x) - sc • x‖
          ≤ sc⁻¹ * (ε / 2 * (sc * ‖x‖)) := mul_le_mul_of_nonneg_left hbn (inv_pos.mpr hsc_pos).le
        _ = ε / 2 * ‖x‖ := by field_simp
        _ < ε := by nlinarith
    have hFr_stab : LipStable Fr := h3_app Fr hFr_lip1 hFr_lip2 hFr_close
    have hF2_stab : LipStable F₂ := by
      have heq : F₂ = S * Fr * S⁻¹ := by simp [Fr]; group
      rw [heq]
      exact lipStable_conj hS_lip hFr_stab
    have hF_stab : LipStable F := by
      have heq : F = TFp⁻¹ * (L.toEquiv * F₂) * Tp⁻¹ := by
        have hL : L.toEquiv * Linv = 1 := by
          ext1 y; exact L.apply_symm_apply y
        symm
        calc TFp⁻¹ * (L.toEquiv * F₂) * Tp⁻¹
            = TFp⁻¹ * ((L.toEquiv * Linv) * TFp * F * Tp) * Tp⁻¹ := by simp only [F₂]; group
          _ = TFp⁻¹ * (1 * TFp * F * Tp) * Tp⁻¹ := by rw [hL]
          _ = F := by group
      rw [heq]
      have hL_stab : LipStable L.toEquiv := lipStable_cle_pos_det L hLdet
      have hTp_stab : LipStable Tp := lipStable_translation p
      have hTFp_stab : LipStable TFp := lipStable_translation (-F p)
      exact lipStable_mul (lipStable_mul (lipStable_inv hTFp_stab) (lipStable_mul hL_stab hF2_stab))
        (lipStable_inv hTp_stab)
    have hf1_stab : LipStable f₁ := by
      rw [← eucToSph_sphToEuc p₀ f₁ hf1_p]
      exact lipStable_eucToSph p₀ F hF_stab
    have hf_eq : f = r⁻¹ * f₁ := by simp [f₁]
    rw [hf_eq]
    exact lipStable_mul (lipStable_inv hr_stab) hf1_stab

end OMA.R_mo_462318_R1

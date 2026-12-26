import OMAReductions.R_mo_265431_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_mo_265431_R1.H4` to Finite-Horizon Block Rounding

Decomposes local stability on centroid-centered `ε`-disks into three modular steps:
- `H1`: Affine equivariance of `region` and `centroid` under positive dilations and translations.
- `H2`: Block Markov bound for near-disk events under the product measure `angleStream`.
- `H3`: Finite-horizon block rounding: every unit centroid-centered `δ`-near-disk contracts in
  finitely many steps to a `(δ / 2)`-near-disk of inner radius at least `1 - C * δ`, outside
  arbitrarily small failure probability `q`.
-/

namespace OMA.R_mo_265431_R1_H4_R1

open OMA.S_mo_265431 MeasureTheory
open scoped ENNReal

private lemma region_antitone (R : Set ℂ) (θ : ℕ → ℝ) :
    Antitone (region R θ) := by
  refine antitone_nat_of_succ_le fun n => ?_
  dsimp [region]
  split_ifs
  · exact Set.inter_subset_left
  · exact Set.empty_subset _

private lemma continuous_rotateAbout (c : ℂ) (α : ℝ) :
    Continuous (rotateAbout c α) := by
  unfold rotateAbout
  fun_prop

private lemma isCompact_region {R : Set ℂ} (hK : IsCompact R) (θ : ℕ → ℝ) :
    ∀ n : ℕ, IsCompact (region R θ n)
  | 0 => hK
  | n + 1 => by
    have ih := isCompact_region hK θ n
    dsimp [region]
    split_ifs
    · exact ih.inter (ih.image (continuous_rotateAbout _ _))
    · exact isCompact_empty

private lemma image_closedBall_affine (c a : ℂ) {s r : ℝ} (hs : 0 < s) :
    (fun z : ℂ => c + (s : ℂ) * z) '' Metric.closedBall a r =
      Metric.closedBall (c + (s : ℂ) * a) (s * r) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have hsub : c + (s : ℂ) * z - (c + (s : ℂ) * a) = (s : ℂ) * (z - a) := by ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hz hs.le
  · intro hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    refine ⟨(s⁻¹ : ℂ) * (w - c), ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : (s⁻¹ : ℂ) * (w - c) - a = (s⁻¹ : ℂ) * (w - (c + (s : ℂ) * a)) := by
        have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
        field_simp [hs0]
        ring
      rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le]
      have h1 := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hs.le)
      rwa [inv_mul_cancel_left₀ hs.ne'] at h1
    · have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
      field_simp [hs0]
      ring

private lemma nonempty_interior_of_closedBall {S : Set ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hsub : Metric.closedBall c r ⊆ S) : (interior S).Nonempty := by
  refine ⟨c, ?_⟩
  have hball : Metric.ball c r ⊆ interior S :=
    interior_maximal (Metric.ball_subset_closedBall.trans hsub) Metric.isOpen_ball
  exact hball (Metric.mem_ball_self hr)

private lemma r_lb_aux_bound {C ε : ℝ} {r_lb : ℕ → ℝ} (hC : 0 < C) (hε : 0 < ε)
    (h4 : 4 * C * ε ≤ 1) (h0 : r_lb 0 = 1)
    (hsucc : ∀ j, r_lb (j + 1) = r_lb j * (1 - C * (ε / (2 : ℝ) ^ j))) :
    ∀ k : ℕ, 1 - 2 * C * ε + 2 * C * (ε / (2 : ℝ) ^ k) ≤ r_lb k
  | 0 => by
    rw [h0]
    simp only [pow_zero, div_one]
    linarith
  | k + 1 => by
    have ih := r_lb_aux_bound hC hε h4 h0 hsucc k
    rw [hsucc k]
    set u := 1 - 2 * C * ε + 2 * C * (ε / (2 : ℝ) ^ k)
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hδ_le : ε / (2 : ℝ) ^ k ≤ ε := div_le_self hε.le hpow
    have hCδ_nonneg : 0 ≤ C * (ε / (2 : ℝ) ^ k) := by positivity
    have hCδ_le : C * (ε / (2 : ℝ) ^ k) ≤ 1 := by
      have : C * (ε / (2 : ℝ) ^ k) ≤ C * ε := mul_le_mul_of_nonneg_left hδ_le hC.le
      linarith
    have hu_le : u ≤ 1 := by
      dsimp only [u]
      have : 2 * C * (ε / (2 : ℝ) ^ k) ≤ 2 * C * ε := by
        nlinarith
      linarith
    have hmul : u * (1 - C * (ε / (2 : ℝ) ^ k)) ≤
        r_lb k * (1 - C * (ε / (2 : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hstep : 1 - 2 * C * ε + 2 * C * (ε / (2 : ℝ) ^ (k + 1)) ≤
        u * (1 - C * (ε / (2 : ℝ) ^ k)) := by
      have hdiv : ε / (2 : ℝ) ^ (k + 1) = (ε / (2 : ℝ) ^ k) / 2 := by
        rw [pow_succ, div_div]
      rw [hdiv]
      dsimp only [u]
      nlinarith
    exact hstep.trans hmul

private lemma compl_iInter_subset_iUnion_diff {α : Type*} {A : ℕ → Set α} (h0 : A 0 = Set.univ) :
    (⋂ k : ℕ, A k)ᶜ ⊆ ⋃ k : ℕ, A k \ A (k + 1) := by
  classical
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_iInter, not_forall] at hx
  let m := Nat.find hx
  have hm : x ∉ A m := Nat.find_spec hx
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h
    rw [hm0, h0] at hm
    exact hm (Set.mem_univ x)
  obtain ⟨k, hmk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
  rw [hmk] at hm
  have hk : x ∈ A k := by
    by_contra hxk
    have hlt : k < m := by omega
    exact Nat.find_min hx hlt hxk
  exact Set.mem_iUnion.mpr ⟨k, hk, hm⟩

private lemma convex_affine_image {S : Set ℂ} (hC : Convex ℝ S) (c : ℂ) (s : ℝ) :
    Convex ℝ ((fun z : ℂ => c + (s : ℂ) * z) '' S) := by
  let F : ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun z => (s : ℂ) * z
      map_add' := fun x y => mul_add _ _ _
      map_smul' := fun a x => by
        simp only [Complex.real_smul, RingHom.id_apply]
        ring }
  have hC1 : Convex ℝ (F '' S) := hC.linear_image F
  have hC2 : Convex ℝ ((fun w => c + w) '' (F '' S)) := hC1.translate c
  convert hC2 using 1
  ext w
  simp only [F, LinearMap.coe_mk, AddHom.coe_mk, Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(s : ℂ) * z, ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, rfl⟩

/-- Affine equivariance of `region` and `centroid` under translations and positive dilations. -/
def H1 : Prop :=
  ∀ (R : Set ℂ) (c : ℂ) (s : ℝ), 0 < s →
    IsCompact R → Convex ℝ R → (interior R).Nonempty →
    (∀ (θ : ℕ → ℝ) (n : ℕ),
      region ((fun z => c + (s : ℂ) * z) '' R) θ n =
        (fun z => c + (s : ℂ) * z) '' region R θ n) ∧
    centroid ((fun z => c + (s : ℂ) * z) '' R) = c + (s : ℂ) * centroid R

/-- Block Markov inequality for near-disk events under `angleStream`. -/
def H2 : Prop :=
  ∀ (R : Set ℂ), IsCompact R → Convex ℝ R → (interior R).Nonempty →
  ∀ (m N : ℕ) (r₁ δ₁ r₂ δ₂ : ℝ) (q : ℝ≥0∞),
    0 < r₁ → 0 < δ₁ → 0 < r₂ → 0 < δ₂ →
    (∀ S : Set ℂ,
      (∃ r : ℝ, r₁ ≤ r ∧ IsCompact S ∧ Convex ℝ S ∧ 0 < r ∧
        Metric.closedBall (centroid S) r ⊆ S ∧
        S ⊆ Metric.closedBall (centroid S) (r * (1 + δ₁))) →
      angleStream {φ | ¬ ∃ r' : ℝ, r₂ ≤ r' ∧
        IsCompact (region S φ N) ∧ Convex ℝ (region S φ N) ∧ 0 < r' ∧
        Metric.closedBall (centroid (region S φ N)) r' ⊆ region S φ N ∧
        region S φ N ⊆ Metric.closedBall (centroid (region S φ N)) (r' * (1 + δ₂))} ≤ q) →
    angleStream {θ |
      (∃ r : ℝ, r₁ ≤ r ∧ IsCompact (region R θ m) ∧ Convex ℝ (region R θ m) ∧ 0 < r ∧
        Metric.closedBall (centroid (region R θ m)) r ⊆ region R θ m ∧
        region R θ m ⊆ Metric.closedBall (centroid (region R θ m)) (r * (1 + δ₁))) ∧
      ¬ (∃ r' : ℝ, r₂ ≤ r' ∧
        IsCompact (region R θ (m + N)) ∧ Convex ℝ (region R θ (m + N)) ∧ 0 < r' ∧
        Metric.closedBall (centroid (region R θ (m + N))) r' ⊆ region R θ (m + N) ∧
        region R θ (m + N) ⊆ Metric.closedBall (centroid (region R θ (m + N))) (r' * (1 + δ₂)))} ≤ q

/-- Finite-horizon block rounding for unit centroid-centered `δ`-near-disks. -/
def H3 : Prop :=
  ∃ (δ₀ C : ℝ), 0 < δ₀ ∧ 0 < C ∧
    ∀ (δ : ℝ), 0 < δ → δ ≤ δ₀ →
    ∀ (q : ℝ≥0∞), 0 < q →
      ∃ N : ℕ, 1 ≤ N ∧
        ∀ R : Set ℂ, IsCompact R → Convex ℝ R →
          Metric.closedBall (0 : ℂ) 1 ⊆ R → R ⊆ Metric.closedBall (0 : ℂ) (1 + δ) →
          centroid R = 0 →
            angleStream {θ | ¬ ∃ r' : ℝ, 1 - C * δ ≤ r' ∧
              IsCompact (region R θ N) ∧ Convex ℝ (region R θ N) ∧ 0 < r' ∧
              Metric.closedBall (centroid (region R θ N)) r' ⊆ region R θ N ∧
              region R θ N ⊆
                Metric.closedBall (centroid (region R θ N)) (r' * (1 + δ / 2))} ≤ q

theorem main : H1 → H2 → H3 → OMA.R_mo_265431_R1.H4 := by
  intro h1 h2 h3
  rcases h3 with ⟨δ₀, C, hδ₀, hC, hBlock⟩
  set ε : ℝ := min δ₀ (1 / (4 * C))
  have hε_pos : 0 < ε := lt_min hδ₀ (by positivity)
  have hε_le_δ₀ : ε ≤ δ₀ := min_le_left _ _
  have h4Cε : 4 * C * ε ≤ 1 := by
    have hle : ε ≤ 1 / (4 * C) := min_le_right _ _
    have h4C : 0 < 4 * C := by positivity
    exact (le_div_iff₀' h4C).mp hle
  set δ : ℕ → ℝ := fun k => ε / (2 : ℝ) ^ k
  set q : ℕ → ℝ≥0∞ := fun k => (4 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ ^ k
  have hδ_pos : ∀ k, 0 < δ k := fun k => by dsimp [δ]; positivity
  have hδ_le : ∀ k, δ k ≤ δ₀ := fun k => by
    dsimp [δ]
    have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    exact (div_le_self hε_pos.le h1pow).trans hε_le_δ₀
  have hδ_succ : ∀ k, δ (k + 1) = δ k / 2 := fun k => by
    dsimp [δ]
    rw [pow_succ, div_div]
  have hq_pos : ∀ k, 0 < q k := fun k => by
    dsimp [q]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top) ?_
    exact pow_ne_zero k (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
  choose N hN_ge hN_bound using fun k => hBlock (δ k) (hδ_pos k) (hδ_le k) (q k) (hq_pos k)
  let T : ℕ → ℕ := Nat.rec 0 (fun k acc => acc + N k)
  have hT_ge : ∀ k, k ≤ T k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      show k + 1 ≤ T k + N k
      have := hN_ge k
      omega
  let r_lb : ℕ → ℝ := Nat.rec (1 : ℝ) (fun k acc => acc * (1 - C * δ k))
  have hr_lb_half : ∀ k, (1 / 2 : ℝ) ≤ r_lb k := by
    intro k
    have hb := r_lb_aux_bound hC hε_pos h4Cε (r_lb := r_lb) rfl (fun _ => rfl) k
    have hterm : 0 < 2 * C * (ε / (2 : ℝ) ^ k) := by positivity
    linarith
  have hr_lb_pos : ∀ k, 0 < r_lb k := fun k => by linarith [hr_lb_half k]
  refine ⟨ε, (2 : ℝ≥0∞)⁻¹, hε_pos, (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top).bot_lt, ?_⟩
  intro R hK hC_R hball_R hsub_R hcent_R
  have hI_R : (interior R).Nonempty := nonempty_interior_of_closedBall zero_lt_one hball_R
  let A : ℕ → Set (ℕ → ℝ) := fun k =>
    {θ | ∃ r : ℝ, r_lb k ≤ r ∧
      IsCompact (region R θ (T k)) ∧ Convex ℝ (region R θ (T k)) ∧ 0 < r ∧
      Metric.closedBall (centroid (region R θ (T k))) r ⊆ region R θ (T k) ∧
      region R θ (T k) ⊆ Metric.closedBall (centroid (region R θ (T k))) (r * (1 + δ k))}
  have hA0 : A 0 = Set.univ := by
    ext θ
    simp only [A, T, r_lb, δ, pow_zero, div_one, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    refine ⟨1, le_rfl, hK, hC_R, zero_lt_one, ?_, ?_⟩
    · simpa [region, hcent_R] using hball_R
    · simpa [region, hcent_R] using hsub_R
  have hstep_fail : ∀ k, angleStream (A k \ A (k + 1)) ≤ q k := by
    intro k
    have hmark := h2 R hK hC_R hI_R (T k) (N k) (r_lb k) (δ k) (r_lb (k + 1)) (δ (k + 1)) (q k)
      (hr_lb_pos k) (hδ_pos k) (hr_lb_pos (k + 1)) (hδ_pos (k + 1))
    refine hmark ?_
    intro S hS
    rcases hS with ⟨r, hr_ge, hKS, hCS, hr_pos, hballS, hsubS⟩
    set c := centroid S
    set f : ℂ → ℂ := fun z => (r⁻¹ : ℂ) * (z - c)
    set g : ℂ → ℂ := fun z => c + (r : ℂ) * z
    set S₀ := f '' S
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hgf : ∀ z, g (f z) = z := fun z => by
      dsimp [f, g]
      field_simp [hr0]
      ring
    have hfg : ∀ z, f (g z) = z := fun z => by
      dsimp [f, g]
      field_simp [hr0]
      ring
    have hS_eq : S = g '' S₀ := by
      ext w
      constructor
      · intro hw
        exact ⟨f w, ⟨w, hw, rfl⟩, hgf w⟩
      · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩
        rwa [hgf]
    have hK₀ : IsCompact S₀ := hKS.image (by dsimp [f]; fun_prop)
    have hC₀ : Convex ℝ S₀ := by
      have hf_eq : f = fun z => (-(r⁻¹ : ℂ) * c) + ((r⁻¹ : ℝ) : ℂ) * z := by
        ext z
        dsimp [f]
        push_cast
        ring
      rw [show S₀ = (fun z => (-(r⁻¹ : ℂ) * c) + ((r⁻¹ : ℝ) : ℂ) * z) '' S by simp [S₀, hf_eq]]
      exact convex_affine_image hCS _ _
    have hball₀ : Metric.closedBall (0 : ℂ) 1 ⊆ S₀ := by
      intro z hz
      have hgz : g z ∈ Metric.closedBall c r := by
        have hImg := image_closedBall_affine c (0 : ℂ) hr_pos (r := 1)
        simp only [mul_zero, add_zero, mul_one] at hImg
        rw [← hImg]
        exact ⟨z, hz, rfl⟩
      exact ⟨g z, hballS hgz, hfg z⟩
    have hsub₀ : S₀ ⊆ Metric.closedBall (0 : ℂ) (1 + δ k) := by
      rintro _ ⟨w, hw, rfl⟩
      have hw' := hsubS hw
      rw [Metric.mem_closedBall, dist_eq_norm] at hw' ⊢
      simp only [sub_zero, f, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      have hmul := mul_le_mul_of_nonneg_left hw' (inv_nonneg.mpr hr_pos.le)
      rwa [inv_mul_cancel_left₀ hr_pos.ne'] at hmul
    have hI₀ : (interior S₀).Nonempty := nonempty_interior_of_closedBall zero_lt_one hball₀
    have hcent₀ : centroid S₀ = 0 := by
      have hc := (h1 S₀ c r hr_pos hK₀ hC₀ hI₀).2
      rw [← hS_eq] at hc
      have h0 : (r : ℂ) * centroid S₀ = 0 := by
        have : c + (r : ℂ) * centroid S₀ = c := hc.symm
        linear_combination this
      exact (mul_eq_zero.mp h0).resolve_left hr0
    have hreg_eq : ∀ φ, region S φ (N k) = g '' region S₀ φ (N k) := by
      intro φ
      have := (h1 S₀ c r hr_pos hK₀ hC₀ hI₀).1 φ (N k)
      rwa [← hS_eq] at this
    have hsub_fail :
        {φ | ¬ ∃ r' : ℝ, r_lb (k + 1) ≤ r' ∧
          IsCompact (region S φ (N k)) ∧ Convex ℝ (region S φ (N k)) ∧ 0 < r' ∧
          Metric.closedBall (centroid (region S φ (N k))) r' ⊆ region S φ (N k) ∧
          region S φ (N k) ⊆
            Metric.closedBall (centroid (region S φ (N k))) (r' * (1 + δ (k + 1)))} ⊆
        {φ | ¬ ∃ r' : ℝ, 1 - C * δ k ≤ r' ∧
          IsCompact (region S₀ φ (N k)) ∧ Convex ℝ (region S₀ φ (N k)) ∧ 0 < r' ∧
          Metric.closedBall (centroid (region S₀ φ (N k))) r' ⊆ region S₀ φ (N k) ∧
          region S₀ φ (N k) ⊆
            Metric.closedBall (centroid (region S₀ φ (N k))) (r' * (1 + δ k / 2))} := by
      intro φ hφ hgood
      apply hφ
      rcases hgood with ⟨r', hr'_ge, hK', hC', hr'_pos, hball', hsub'⟩
      have hI' : (interior (region S₀ φ (N k))).Nonempty :=
        nonempty_interior_of_closedBall hr'_pos hball'
      have hcent' : centroid (g '' region S₀ φ (N k)) =
          c + (r : ℂ) * centroid (region S₀ φ (N k)) :=
        (h1 (region S₀ φ (N k)) c r hr_pos hK' hC' hI').2
      rw [hreg_eq φ, hδ_succ k]
      refine ⟨r * r', ?_, hK'.image (by dsimp [g]; fun_prop), convex_affine_image hC' c r,
        mul_pos hr_pos hr'_pos, ?_, ?_⟩
      · show r_lb k * (1 - C * δ k) ≤ r * r'
        have h1sub : 0 ≤ 1 - C * δ k := by
          have h1pow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
          have hle : δ k ≤ ε := div_le_self hε_pos.le h1pow
          have : C * δ k ≤ C * ε := mul_le_mul_of_nonneg_left hle hC.le
          linarith
        exact mul_le_mul hr_ge hr'_ge h1sub hr_pos.le
      · rw [hcent', ← image_closedBall_affine c (centroid (region S₀ φ (N k))) hr_pos]
        exact Set.image_mono hball'
      · rw [hcent', mul_assoc, ← image_closedBall_affine c (centroid (region S₀ φ (N k))) hr_pos]
        exact Set.image_mono hsub'
    exact (measure_mono hsub_fail).trans (hN_bound k S₀ hK₀ hC₀ hball₀ hsub₀ hcent₀)
  have hcompl_le : angleStream (⋂ k : ℕ, A k)ᶜ ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc
      angleStream (⋂ k : ℕ, A k)ᶜ
        ≤ angleStream (⋃ k : ℕ, A k \ A (k + 1)) :=
          measure_mono (compl_iInter_subset_iUnion_diff hA0)
      _ ≤ ∑' k : ℕ, angleStream (A k \ A (k + 1)) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, q k := ENNReal.tsum_le_tsum hstep_fail
      _ = (4 : ℝ≥0∞)⁻¹ * ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := by
          dsimp [q]
          rw [ENNReal.tsum_mul_left]
      _ = (4 : ℝ≥0∞)⁻¹ * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = (2 : ℝ≥0∞)⁻¹ := by
          have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
          rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
            ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofNat_ne_top, mul_one]
  have hgood_ge : (2 : ℝ≥0∞)⁻¹ ≤ angleStream (⋂ k : ℕ, A k) := by
    haveI : IsProbabilityMeasure angleStream := by
      unfold angleStream
      infer_instance
    have huniv : (1 : ℝ≥0∞) ≤ angleStream (⋂ k : ℕ, A k) + angleStream (⋂ k : ℕ, A k)ᶜ := by
      calc
        (1 : ℝ≥0∞) = angleStream Set.univ := (measure_univ (μ := angleStream)).symm
        _ = angleStream ((⋂ k : ℕ, A k) ∪ (⋂ k : ℕ, A k)ᶜ) := by rw [Set.union_compl_self]
        _ ≤ angleStream (⋂ k : ℕ, A k) + angleStream (⋂ k : ℕ, A k)ᶜ := measure_union_le _ _
    have hsum : (1 : ℝ≥0∞) ≤ angleStream (⋂ k : ℕ, A k) + (2 : ℝ≥0∞)⁻¹ :=
      huniv.trans (add_le_add le_rfl hcompl_le)
    have h1 : (1 : ℝ≥0∞) = (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by
      simpa using (ENNReal.inv_two_add_inv_two).symm
    rw [h1] at hsum
    exact (ENNReal.add_le_add_iff_right (ENNReal.inv_ne_top.mpr (by norm_num))).mp hsum
  have hsub_pos : (⋂ k : ℕ, A k) ⊆ {θ | 0 < volume (⋂ n : ℕ, region R θ n)} := by
    intro θ hθ
    simp only [Set.mem_iInter, A, Set.mem_setOf_eq] at hθ
    have hanti : Antitone (region R θ) := region_antitone R θ
    have hmeas : ∀ n, NullMeasurableSet (region R θ n) volume := fun n =>
      (isCompact_region hK θ n).isClosed.measurableSet.nullMeasurableSet
    have hfin : ∃ n, volume (region R θ n) ≠ ∞ :=
      ⟨0, (hK.measure_lt_top).ne⟩
    rw [Set.mem_setOf_eq, hanti.measure_iInter hmeas hfin]
    have hvol_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * NNReal.pi := by
      refine ENNReal.mul_pos ?_ ?_
      · exact pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      · exact ENNReal.coe_ne_zero.mpr (NNReal.pi_pos.ne')
    refine lt_of_lt_of_le hvol_pos (le_iInf fun n => ?_)
    rcases hθ n with ⟨r, hr_ge, _, _, _, hball_n, _⟩
    have hhalf_le : (1 / 2 : ℝ) ≤ r := (hr_lb_half n).trans hr_ge
    have hball_sub :
        Metric.ball (centroid (region R θ (T n))) (1 / 2) ⊆ region R θ n := by
      exact Metric.ball_subset_closedBall.trans
        ((Metric.closedBall_subset_closedBall hhalf_le).trans
          (hball_n.trans (hanti (hT_ge n))))
    calc
      ENNReal.ofReal (1 / 2 : ℝ) ^ 2 * NNReal.pi
        = volume (Metric.ball (centroid (region R θ (T n))) (1 / 2)) :=
          (Complex.volume_ball _ _).symm
      _ ≤ volume (region R θ n) := measure_mono hball_sub
  exact hgood_ge.trans (measure_mono hsub_pos)

end OMA.R_mo_265431_R1_H4_R1

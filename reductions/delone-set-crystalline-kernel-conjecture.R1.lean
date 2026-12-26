import OMAStatements.S_delone_set_crystalline_kernel_conjecture
import Mathlib

/-!
Reduction of `delone-set-crystalline-kernel-conjecture` by proving the basic
parameter inequalities `0 < R` and `r ≤ 2 * R`, normalizing the covering radius
to `R = 1` via exact scaling invariance of the crystalline kernel, and
splitting the normalized packing radius `r ∈ (0, 2]` into two regimes:
* `H1`: well-separated Delone sets (`1 ≤ r ≤ 2`, covering standard crystal
  lattices such as `ℤ³`, BCC, and FCC);
* `H2`: dense / small-packing-radius Delone sets (`0 < r < 1`).
-/

namespace OMA.R_delone_set_crystalline_kernel_conjecture_R1

open OMA.S_delone_set_crystalline_kernel_conjecture

private lemma covering_radius_pos {X : Set E3} {r R : ℝ}
    (hpack : IsPackingRadius X r) (hcov : IsCoveringRadius X R) : 0 < R := by
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | rfl
  · obtain ⟨y, _, hy⟩ := hcov 0
    rw [Metric.mem_closedBall] at hy
    linarith [dist_nonneg (x := y) (y := 0)]
  · have hmem : ∀ a : E3, a ∈ X := fun a => by
      obtain ⟨y, hyX, hy⟩ := hcov a
      rw [Metric.mem_closedBall, dist_le_zero] at hy
      rwa [← hy]
    let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (r / 2)
    have hnorm : ‖e0‖ = r / 2 := by
      simp [e0]; exact hpack.1.le
    have h0 : (0 : E3) ∈ X ∩ Metric.ball 0 r := ⟨hmem 0, by simp [hpack.1]⟩
    have he : e0 ∈ X ∩ Metric.ball 0 r := ⟨hmem e0, by
      rw [Metric.mem_ball, dist_zero_right, hnorm]; linarith [hpack.1]⟩
    have heq : e0 = 0 := hpack.2 0 he h0
    have : r / 2 = 0 := by rw [← hnorm, heq, norm_zero]
    linarith [hpack.1]

private lemma packing_le_two_covering {X : Set E3} {r R : ℝ}
    (hpack : IsPackingRadius X r) (hcov : IsCoveringRadius X R) : r ≤ 2 * R := by
  have hR : 0 < R := covering_radius_pos hpack hcov
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hxX, _⟩ := hcov 0
  let δ : ℝ := (r - 2 * R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let v : E3 := EuclideanSpace.single (0 : Fin 3) (R + δ)
  have hvnorm : ‖v‖ = R + δ := by
    simp [v, abs_of_pos (show 0 < R + δ by linarith)]
  let a : E3 := x + v
  obtain ⟨y, hyX, hya⟩ := hcov a
  rw [Metric.mem_closedBall] at hya
  have hxy_ne : x ≠ y := by
    intro heq
    subst heq
    have hdxa : dist x a = R + δ := by
      simp [a, dist_eq_norm, hvnorm]
    linarith
  have hdxy : dist x y < r := by
    have hxa : dist x a = R + δ := by simp [a, dist_eq_norm, hvnorm]
    have htri : dist x y ≤ dist x a + dist a y := dist_triangle x a y
    rw [dist_comm a y] at htri
    dsimp only [δ] at hxa htri
    linarith
  have hxin : x ∈ X ∩ Metric.ball x r := ⟨hxX, Metric.mem_ball_self hpack.1⟩
  have hyin : y ∈ X ∩ Metric.ball x r := ⟨hyX, by rw [Metric.mem_ball, dist_comm]; exact hdxy⟩
  exact hxy_ne (hpack.2 x hxin hyin)

private lemma scale_packing {X : Set E3} {r c : ℝ} (hc : 0 < c)
    (hpack : IsPackingRadius X r) :
    IsPackingRadius ((fun y => c • y) '' X) (c * r) := by
  refine ⟨mul_pos hc hpack.1, fun a => ?_⟩
  rintro _ ⟨⟨x, hxX, rfl⟩, hxball⟩ _ ⟨⟨y, hyX, rfl⟩, hyball⟩
  rw [Metric.mem_ball] at hxball hyball
  have hx' : x ∈ X ∩ Metric.ball (c⁻¹ • a) r := by
    refine ⟨hxX, ?_⟩
    rw [Metric.mem_ball]
    have : dist x (c⁻¹ • a) = c⁻¹ * dist (c • x) a := by
      rw [dist_eq_norm, dist_eq_norm, show c • x - a = c • (x - c⁻¹ • a) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    rw [this]
    have := mul_lt_mul_of_pos_left hxball (inv_pos.mpr hc)
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  have hy' : y ∈ X ∩ Metric.ball (c⁻¹ • a) r := by
    refine ⟨hyX, ?_⟩
    rw [Metric.mem_ball]
    have : dist y (c⁻¹ • a) = c⁻¹ * dist (c • y) a := by
      rw [dist_eq_norm, dist_eq_norm, show c • y - a = c • (y - c⁻¹ • a) by
        rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
      field_simp
    rw [this]
    have := mul_lt_mul_of_pos_left hyball (inv_pos.mpr hc)
    rwa [inv_mul_cancel_left₀ hc.ne'] at this
  rw [hpack.2 (c⁻¹ • a) hx' hy']

private lemma scale_covering {X : Set E3} {R c : ℝ} (hc : 0 < c)
    (hcov : IsCoveringRadius X R) :
    IsCoveringRadius ((fun y => c • y) '' X) (c * R) := by
  intro a
  obtain ⟨x, hxX, hxb⟩ := hcov (c⁻¹ • a)
  rw [Metric.mem_closedBall] at hxb
  refine ⟨c • x, ⟨x, hxX, rfl⟩, ?_⟩
  rw [Metric.mem_closedBall]
  have : dist (c • x) a = c * dist x (c⁻¹ • a) := by
    rw [dist_eq_norm, dist_eq_norm, show c • x - a = c • (x - c⁻¹ • a) by
      rw [smul_sub, smul_inv_smul₀ hc.ne'], norm_smul, Real.norm_of_nonneg hc.le]
  rw [this]
  exact mul_le_mul_of_nonneg_left hxb hc.le

private lemma scale_kernel {X : Set E3} {R c : ℝ} (hc : 0 < c) {x : E3}
    (hx : c • x ∈ kernel ((fun y => c • y) '' X) (c * R)) : x ∈ kernel X R := by
  have hxX : x ∈ X := by
    obtain ⟨y, hyX, hy⟩ := hx.1
    have : y = x := smul_right_injective E3 hc.ne' hy
    rwa [← this]
  refine ⟨hxX, fun A ⟨hdet, hstab⟩ => ?_⟩
  refine hx.2 A ⟨hdet, ?_⟩
  ext z
  constructor
  · rintro ⟨w, ⟨⟨u, huX, rfl⟩, hwball⟩, rfl⟩
    rw [Metric.mem_closedBall] at hwball
    have huball : u ∈ cluster X x (2 * R) := by
      refine ⟨huX, ?_⟩
      rw [Metric.mem_closedBall]
      have : dist (c • u) (c • x) = c * dist u x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this] at hwball
      nlinarith
    have hAu : about x A u ∈ cluster X x (2 * R) := by
      rw [← hstab]; exact ⟨u, huball, rfl⟩
    have heq : about (c • x) A (c • u) = c • about x A u := by
      unfold about
      rw [← smul_sub, map_smul, smul_add]
    rw [heq]
    refine ⟨⟨about x A u, hAu.1, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall]
    have : dist (c • about x A u) (c • x) = c * dist (about x A u) x := by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
    rw [this]
    have := Metric.mem_closedBall.mp hAu.2
    nlinarith
  · rintro ⟨⟨v, hvX, rfl⟩, hvball⟩
    rw [Metric.mem_closedBall] at hvball
    have hvd : v ∈ cluster X x (2 * R) := by
      refine ⟨hvX, ?_⟩
      rw [Metric.mem_closedBall]
      have : dist (c • v) (c • x) = c * dist v x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this] at hvball
      nlinarith
    rw [← hstab] at hvd
    obtain ⟨u, hucl, rfl⟩ := hvd
    refine ⟨c • u, ⟨⟨u, hucl.1, rfl⟩, ?_⟩, ?_⟩
    · rw [Metric.mem_closedBall]
      have : dist (c • u) (c • x) = c * dist u x := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hc.le]
      rw [this]
      have := Metric.mem_closedBall.mp hucl.2
      nlinarith
    · unfold about
      dsimp only
      rw [← smul_sub, map_smul, smul_add]

/-- Well-separated normalized Delone sets (`R = 1` minimal covering radius, `1 ≤ r ≤ 2`). -/
def H1 : Prop :=
  ∃ k : ℝ, ∀ (X : Set E3) (r : ℝ), 1 ≤ r → r ≤ 2 →
    IsPackingRadius X r → IsCoveringRadius X 1 →
    (∀ R', IsCoveringRadius X R' → 1 ≤ R') →
    ∀ a : E3, (kernel X 1 ∩ Metric.closedBall a k).Nonempty

/-- Dense normalized Delone sets (`R = 1` minimal covering radius, `0 < r < 1`). -/
def H2 : Prop :=
  ∃ k : ℝ, ∀ (X : Set E3) (r : ℝ), 0 < r → r < 1 →
    IsPackingRadius X r → IsCoveringRadius X 1 →
    (∀ R', IsCoveringRadius X R' → 1 ≤ R') →
    ∀ a : E3, (kernel X 1 ∩ Metric.closedBall a k).Nonempty

theorem main : H1 → H2 → type_of% @OMA.S_delone_set_crystalline_kernel_conjecture.main := by
  rintro ⟨k1, h1⟩ ⟨k2, h2⟩
  refine ⟨max k1 k2, fun X r R hpack hcov hmin a => ?_⟩
  have hRpos : 0 < R := covering_radius_pos hpack hcov
  have hrle : r ≤ 2 * R := packing_le_two_covering hpack hcov
  let Y : Set E3 := (fun y => R⁻¹ • y) '' X
  have hYpack : IsPackingRadius Y (r / R) := by
    have := scale_packing (inv_pos.mpr hRpos) hpack
    simpa [Y, div_eq_inv_mul] using this
  have hYcov : IsCoveringRadius Y 1 := by
    have := scale_covering (inv_pos.mpr hRpos) hcov
    simpa [Y, inv_mul_cancel₀ hRpos.ne'] using this
  have hYmin : ∀ R', IsCoveringRadius Y R' → 1 ≤ R' := by
    intro R' hR'
    have hXcov : IsCoveringRadius X (R * R') := by
      have := scale_covering hRpos hR'
      have hYX : (fun y => R • y) '' Y = X := by
        ext z; constructor
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [smul_inv_smul₀ hRpos.ne'] using hu
        · intro hz; exact ⟨R⁻¹ • z, ⟨z, hz, rfl⟩, smul_inv_smul₀ hRpos.ne' z⟩
      rwa [hYX] at this
    have := hmin (R * R') hXcov
    nlinarith
  have hres : ∃ y ∈ kernel Y 1, dist y (R⁻¹ • a) ≤ max k1 k2 := by
    by_cases h1r : 1 ≤ r / R
    · obtain ⟨y, hyK, hyB⟩ := h1 Y (r / R) h1r (by rw [div_le_iff₀ hRpos]; linarith) hYpack hYcov hYmin (R⁻¹ • a)
      exact ⟨y, hyK, le_trans (Metric.mem_closedBall.mp hyB) (le_max_left _ _)⟩
    · have hrpos : 0 < r / R := div_pos hpack.1 hRpos
      obtain ⟨y, hyK, hyB⟩ := h2 Y (r / R) hrpos (lt_of_not_ge h1r) hYpack hYcov hYmin (R⁻¹ • a)
      exact ⟨y, hyK, le_trans (Metric.mem_closedBall.mp hyB) (le_max_right _ _)⟩
  obtain ⟨y, hyK, hyB⟩ := hres
  have hxK : R • y ∈ kernel X R := by
    have := scale_kernel (X := X) (R := R) (inv_pos.mpr hRpos) (x := R • y)
    have h1eq : R⁻¹ • (R • y) = y := inv_smul_smul₀ hRpos.ne' y
    have h2eq : R⁻¹ * R = 1 := inv_mul_cancel₀ hRpos.ne'
    exact this (by simpa [Y, h1eq, h2eq] using hyK)
  refine ⟨R • y, hxK, ?_⟩
  rw [Metric.mem_closedBall]
  have hdist : dist (R • y) a = R * dist y (R⁻¹ • a) := by
    rw [dist_eq_norm, dist_eq_norm, show R • y - a = R • (y - R⁻¹ • a) by
      rw [smul_sub, smul_inv_smul₀ hRpos.ne'], norm_smul, Real.norm_of_nonneg hRpos.le]
  rw [hdist]
  nlinarith

end OMA.R_delone_set_crystalline_kernel_conjecture_R1

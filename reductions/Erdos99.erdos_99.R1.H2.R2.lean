import OMAReductions.R_Erdos99_erdos_99_R1

open Set Metric EuclideanGeometry Filter
open scoped InnerProductSpace Topology

namespace OMA.R_Erdos99_erdos_99_R1_H2_R2

-- The sign of the first nonzero coefficient through order two controls
-- squared length along a parabolic path. Use s = -1 for shortening.
def H1 : Prop :=
  ∀ (x u a : ℝ²) (s : ℝ),
    (0 < s * ⟪x, u⟫_ℝ ∨
      (⟪x, u⟫_ℝ = 0 ∧ 0 < s * (‖u‖ ^ 2 + 2 * ⟪x, a⟫_ℝ))) →
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      0 < s * (‖x + t • u + t ^ 2 • a‖ ^ 2 - ‖x‖ ^ 2)

-- Residual problem under second-order stability. For contacts we can
-- require strict expansion since a small dilation of order two preserves
-- strict shortening of the finitely many diameter pairs.
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    diam (A : Set ℝ²) ≤ 2 * Real.sqrt n →
    (∀ v w : ℝ² → ℝ²,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 →
        0 < ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧
          0 < ‖v p - v q‖ ^ 2 + 2 * ⟪p - q, w p - w q⟫_ℝ)) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set ℝ²) ∧
        0 ≤ ⟪p - q, v p - v q⟫_ℝ ∧
        (⟪p - q, v p - v q⟫_ℝ = 0 →
          0 ≤ ‖v p - v q‖ ^ 2 + 2 * ⟪p - q, w p - w q⟫_ℝ)) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ∃ B : Finset ℝ², B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set ℝ²) < diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R1.H2 := by
  classical
  intro sign core
  filter_upwards [core] with n hn
  intro A hc sep unit bound _balance free
  by_contra no
  apply no
  refine hn A hc sep unit bound ?_ free
  intro v w contact
  by_contra fail
  let f (t : ℝ) (p : ℝ²) := p + t • v p + t ^ 2 • w p
  have changeSq (p q : ℝ²) (s : ℝ)
      (h : 0 < s * ⟪p - q, v p - v q⟫_ℝ ∨
        (⟪p - q, v p - v q⟫_ℝ = 0 ∧
          0 < s * (‖v p - v q‖ ^ 2 + 2 * ⟪p - q, w p - w q⟫_ℝ))) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < s * (dist (f t p) (f t q) ^ 2 - dist p q ^ 2) := by
    filter_upwards [sign _ _ _ s h] with t ht
    have e : f t p - f t q = p - q + t • (v p - v q) + t ^ 2 • (w p - w q) := by
      unfold f
      rw [smul_sub, smul_sub]
      abel
    rw [dist_eq_norm, dist_eq_norm, e]
    exact ht
  have pairs (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) :
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (p ≠ q → 1 ≤ dist (f t p) (f t q)) ∧
        dist (f t p) (f t q) < diam (A : Set ℝ²) := by
    have cont : Continuous (fun t : ℝ => dist (f t p) (f t q)) := by
      unfold f
      fun_prop
    have z : dist (f 0 p) (f 0 q) = dist p q := by simp [f]
    refine Eventually.and ?_ ?_
    · by_cases he : p = q
      · exact Eventually.of_forall fun _ h => (h he).elim
      by_cases hu : dist p q = 1
      · filter_upwards [changeSq p q 1 (by simpa using contact p hp q hq hu)] with t ht _
        rw [one_mul, sub_pos, sq_lt_sq₀ dist_nonneg dist_nonneg, hu] at ht
        exact ht.le
      have lt : 1 < dist (f 0 p) (f 0 q) := z ▸ (sep p hp q hq he).lt_of_ne (Ne.symm hu)
      exact (eventually_nhdsWithin_of_eventually_nhds
        (continuousAt_const.eventually_lt cont.continuousAt lt)).mono fun _ h _ => h.le
    · by_cases hd : dist p q = diam (A : Set ℝ²)
      · have neg : ⟪p - q, v p - v q⟫_ℝ < 0 ∨
            (⟪p - q, v p - v q⟫_ℝ = 0 ∧
              ‖v p - v q‖ ^ 2 + 2 * ⟪p - q, w p - w q⟫_ℝ < 0) := by
          by_contra! h
          exact fail ⟨p, hp, q, hq, hd, h.1, h.2⟩
        filter_upwards [changeSq p q (-1) (by simpa only [neg_one_mul, neg_pos] using neg)] with t ht
        rw [neg_one_mul, neg_sub, sub_pos, sq_lt_sq₀ dist_nonneg dist_nonneg, hd] at ht
        exact ht
      have lt : dist (f 0 p) (f 0 q) < diam (A : Set ℝ²) := by
        rw [z]
        exact (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq).lt_of_ne hd
      exact eventually_nhdsWithin_of_eventually_nhds
        (cont.continuousAt.eventually_lt continuousAt_const lt)
  obtain ⟨t, ht⟩ := ((Finset.eventually_all A).mpr fun p hp =>
    (Finset.eventually_all A).mpr fun q hq => pairs p hp q hq).exists
  have inj : Set.InjOn (f t) (A : Set ℝ²) := by
    intro p hp q hq e
    by_contra ne
    have h := (ht p hp q hq).1 ne
    rw [e, dist_self] at h
    norm_num at h
  apply no
  let B := A.image (f t)
  refine ⟨B, (Finset.card_image_of_injOn inj).trans hc, ?_, ?_⟩
  · intro x hx y hy ne
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    exact (ht p hp q hq).1 fun e => ne (congrArg (f t) e)
  · obtain ⟨p, hp, _⟩ := unit
    have hb : B.Nonempty := ⟨_, Finset.mem_image_of_mem (f t) hp⟩
    obtain ⟨z, hz, hm⟩ := Finset.exists_max_image (B ×ˢ B)
      (fun z : ℝ² × ℝ² => dist z.1 z.2) (hb.product hb)
    refine lt_of_le_of_lt (diam_le_of_forall_dist_le (dist_nonneg (x := z.1) (y := z.2))
      (fun x hx y hy => hm (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))) ?_
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hz
    obtain ⟨x, hx', ex⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', ey⟩ := Finset.mem_image.mp hy
    rw [← ex, ← ey]
    exact (ht x hx' y hy').2

end OMA.R_Erdos99_erdos_99_R1_H2_R2
